/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.Quantum.Code.FiveQubitSlices

/-!
# Every `((5, 2, 3))` code is a stabilizer code up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
This file contains the step of the proof that leaves the stabilizer formalism: a `((5, 2, 3))`
code, not assumed to be a stabilizer code, becomes one after a unitary on each qubit.

By `FiveQubit513.exists_isFrameAt` the code has a frame at each of the five qubits. Two frames
at different qubits `a ≠ a'` are compatible at every third qubit: conjugating a product of
reflections of the first frame by one of the second gives a product of reflections on the
qubits other than `a` that fixes the code, so by the uniqueness clause of the first frame each
factor is kept or negated; a reflection that commutes or anticommutes with `X`, `Y` and `Z` is
one of them up to sign. Hence one unitary per qubit turns all fifteen products into Pauli
operators, three with support the complement of each qubit, and a subspace of dimension two
fixed by sixteen Pauli operators is the code space of the stabilizer they generate.

## Main statements

* `Code442.IsReflection.eq_pauliMat_of_commute_or_anticommute`: a rigidity of reflections.
* `FiveQubit513.IsFrameAt.exists_pauliMat_conj`: frames at different qubits are compatible.
* `FiveQubit513.exists_pauli_frames`: common frames, in which the code is fixed by three Pauli
  operators supported on the complement of each qubit.
* `FiveQubit513.isStabilizerCode_of_pauli_frames`: the counting step.
* `FiveQubit513.exists_localUnitary_isStabilizerCode`: the conclusion.
-/

open Matrix Module MagicTwirl SteaneTransversal

namespace Code442

attribute [local simp] F2.add_self

/-- The Pauli matrices `X`, `Y`, `Z` are reflections. -/
theorem isReflection_pauliMat (i : Fin 3) : IsReflection (pauliMat i) := by
  refine ⟨?_, ?_, ?_⟩
  · ext s t
    fin_cases i <;> rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
      simp [pauliMat, sigmaX, sigmaY, sigmaZ, xzMat_apply, Matrix.conjTranspose_apply]
  · fin_cases i <;> simp [pauliMat, sigmaX, sigmaY, sigmaZ, xzMat_apply, Matrix.trace, F2.sum_eq]
  · ext s t
    fin_cases i <;> rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
      simp [pauliMat, sigmaX, sigmaY, sigmaZ, xzMat_apply, Matrix.mul_apply]

/-- The six matrices `±X`, `±Y`, `±Z` are different: if `σ_i = ±σ_j` then `i = j`. -/
theorem eq_of_pauliMat_eq_or_eq_neg {i j : Fin 3}
    (h : pauliMat i = pauliMat j ∨ pauliMat i = -pauliMat j) : i = j := by
  have e : ∀ M N : Matrix F2 F2 ℂ, M = N → M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 :=
    fun M N h => by subst h; exact ⟨rfl, rfl⟩
  rcases h with h | h <;> have h' := e _ _ h <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, sigmaX, sigmaY, sigmaZ, xzMat_apply, Complex.ext_iff] at h' ⊢

/-- The conjugate `Wᴴ R W` of a reflection `R` by a unitary `W` is a reflection. -/
theorem IsReflection.conj {R W : Matrix F2 F2 ℂ} (hR : IsReflection R) (hW : W * Wᴴ = 1) :
    IsReflection (Wᴴ * R * W) := by
  obtain ⟨hH, htr, hsq⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, htr]
  · calc Wᴴ * R * W * (Wᴴ * R * W) = Wᴴ * (R * (W * Wᴴ) * R) * W := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hW, Matrix.mul_one, hsq, Matrix.mul_one]
          exact (mul_eq_one_comm.1 hW)


/-- A one-qubit reflection that commutes or anticommutes with each of `X`, `Y`, `Z` is one of
them up to sign. -/
theorem IsReflection.eq_pauliMat_of_commute_or_anticommute {R : Matrix F2 F2 ℂ}
    (hR : IsReflection R)
    (h : ∀ i : Fin 3, R * pauliMat i = pauliMat i * R ∨ R * pauliMat i = -(pauliMat i * R)) :
    ∃ j : Fin 3, R = pauliMat j ∨ R = -pauliMat j := by
  obtain ⟨hH, htr, hsq⟩ := hR
  obtain ⟨h00, h11, h01, h10⟩ := entries_of_hermitian hH htr
  have hn := bloch_norm hH htr hsq
  set a := blochX R
  set b := blochY R
  set c := blochZ R
  have k0 : a * b = 0 ∧ a * c = 0 := by
    rcases h 0 with e | e <;>
    · have e1 := congrFun (congrFun e 0) 0
      have e2 := congrFun (congrFun e 0) 1
      simp [pauliMat, sigmaX, Matrix.mul_apply, F2.sum_eq, xzMat_apply, h00, h11, h01, h10]
        at e1 e2
      simp only [Complex.ext_iff] at e1 e2
      simp at e1 e2
      constructor <;> nlinarith
  have k1 : b * c = 0 := by
    rcases h 1 with e | e <;>
    · have e1 := congrFun (congrFun e 0) 0
      have e2 := congrFun (congrFun e 0) 1
      simp [pauliMat, sigmaY, Matrix.mul_apply, F2.sum_eq, xzMat_apply, h00, h11, h01, h10]
        at e1 e2
      simp only [Complex.ext_iff] at e1 e2
      simp at e1 e2
      nlinarith
  obtain ⟨F0, F1, F2'⟩ := eq_pauliMat_of_bloch_ne_zero ⟨hH, htr, hsq⟩
    (by rw [← mul_pow, k0.1, zero_pow two_ne_zero])
    (by rw [← mul_pow, k1, zero_pow two_ne_zero])
    (by rw [← mul_pow, k0.2, zero_pow two_ne_zero])
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨2, F2' fun hc => by change c = 0 at hc; rw [ha, hb, hc] at hn; norm_num at hn⟩
    · exact ⟨1, F1 hb⟩
  · exact ⟨0, F0 ha⟩

end Code442

namespace FiveQubit513

open Code442

/-- If `H² = 1` and `H G H = ±G`, then `G` and `H` commute or anticommute, and so do their
conjugates by a unitary `W`. -/
theorem conj_commute_or_anticommute {W G H : Matrix F2 F2 ℂ} (hu2 : Wᴴ * W = 1)
    (hH : H * H = 1) (h : H * G * H = G ∨ H * G * H = -G) :
    W * G * Wᴴ * (W * H * Wᴴ) = W * H * Wᴴ * (W * G * Wᴴ) ∨
      W * G * Wᴴ * (W * H * Wᴴ) = -(W * H * Wᴴ * (W * G * Wᴴ)) := by
  have e : H * G = H * G * H * H := by rw [Matrix.mul_assoc _ H H, hH, Matrix.mul_one]
  have hHG : H * G = G * H ∨ H * G = -(G * H) := by
    rcases h with h | h
    · exact Or.inl (by rw [e, h])
    · exact Or.inr (by rw [e, h, Matrix.neg_mul])
  have hW : ∀ A B : Matrix F2 F2 ℂ, W * A * Wᴴ * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
    intro A B
    calc W * A * Wᴴ * (W * B * Wᴴ) = W * A * (Wᴴ * W) * B * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (A * B) * Wᴴ := by rw [hu2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hW, hW]
  rcases hHG with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e, Matrix.mul_neg, Matrix.neg_mul, neg_neg])

/-- Every factor of a product of Pauli matrices in unitary frames is Hermitian and squares to
the identity. -/
theorem frameOp_conjTranspose_and_mul_self {a : Fin 5} {V : Fin 5 → Matrix F2 F2 ℂ}
    (hV : ∀ q, V q ∈ Matrix.unitaryGroup F2 ℂ) (i : Fin 3) (q : Fin 5) :
    (frameOp a V i q)ᴴ = frameOp a V i q ∧ frameOp a V i q * frameOp a V i q = 1 := by
  unfold frameOp
  split_ifs
  · simp
  · have hR := (isReflection_pauliMat i).conj (W := V q) (Matrix.mem_unitaryGroup_iff.1 (hV q))
    exact ⟨hR.1, hR.2.2⟩

/-- A factor of a product of Pauli matrices in unitary frames at a qubit `q ≠ a` is a
reflection. -/
theorem isReflection_frameOp {a : Fin 5} {V : Fin 5 → Matrix F2 F2 ℂ}
    (hV : ∀ q, V q ∈ Matrix.unitaryGroup F2 ℂ) (i : Fin 3) {q : Fin 5} (hq : q ≠ a) :
    IsReflection (frameOp a V i q) := by
  simp only [frameOp, hq, ite_false]
  exact (isReflection_pauliMat i).conj (Matrix.mem_unitaryGroup_iff.1 (hV q))

/-- **Frames at different qubits are compatible.** For frames `V` at `a` and `V'` at `a' ≠ a`
of the same code, and a qubit `q` other than `a` and `a'`, the Pauli matrices of the frame
`V q` are, in the frame `V' q`, Pauli matrices up to sign. -/
theorem IsFrameAt.exists_pauliMat_conj {Q : QCode (Fin 5 → F2)} {a a' : Fin 5}
    {V V' : Fin 5 → Matrix F2 F2 ℂ} (hV : IsFrameAt Q a V) (hV' : IsFrameAt Q a' V')
    (haa' : a ≠ a') {q : Fin 5} (hq : q ≠ a) (hq' : q ≠ a') (i : Fin 3) :
    ∃ j : Fin 3, V' q * ((V q)ᴴ * pauliMat i * V q) * (V' q)ᴴ = pauliMat j ∨
      V' q * ((V q)ᴴ * pauliMat i * V q) * (V' q)ᴴ = -pauliMat j := by
  set g := frameOp a V i
  have hgq : g q = (V q)ᴴ * pauliMat i * V q := by simp [g, frameOp, hq]
  have hcomm : ∀ i' : Fin 3, frameOp a' V' i' q * g q * frameOp a' V' i' q = g q ∨
      frameOp a' V' i' q * g q * frameOp a' V' i' q = -g q := by
    intro i'
    set g' := frameOp a' V' i'
    set r : Fin 5 → Matrix F2 F2 ℂ := fun p => g' p * g p * g' p
    have hg'a' : g' a' = 1 := by simp [g', frameOp]
    have hga : g a = 1 := by simp [g, frameOp]
    have hfix : ∀ ψ ∈ Q, piKron r *ᵥ ψ = ψ := by
      intro ψ hψ
      have : piKron r = piKron g' * piKron g * piKron g' := by
        rw [piKron_mul, piKron_mul]
      rw [this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV'.fix i' ψ hψ, hV.fix i ψ hψ,
        hV'.fix i' ψ hψ]
    have hra : r a = 1 := by
      simp only [r, hga, Matrix.mul_one]
      exact (frameOp_conjTranspose_and_mul_self hV'.unitary i' a).2
    have hrq : ∀ p, p ≠ a → IsReflection (r p) := by
      intro p hp
      obtain ⟨h1, h2⟩ := frameOp_conjTranspose_and_mul_self hV'.unitary i' p
      have h := (isReflection_frameOp hV.unitary i hp).conj (W := g' p) (by rw [h1, h2])
      rwa [h1] at h
    obtain ⟨i₀, hi₀⟩ := hV.unique r hra hrq hfix
    have hii₀ : i = i₀ := by
      have h := hi₀ a' haa'.symm
      simp only [r, hg'a', Matrix.one_mul, Matrix.mul_one, g, frameOp, haa'.symm, ite_false] at h
      have hu : V a' * (V a')ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (hV.unitary a')
      have key : ∀ M : Matrix F2 F2 ℂ,
          V a' * ((V a')ᴴ * M * V a') * (V a')ᴴ = M := fun M => by
        calc V a' * ((V a')ᴴ * M * V a') * (V a')ᴴ =
              V a' * (V a')ᴴ * M * (V a' * (V a')ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = M := by rw [hu, Matrix.one_mul, Matrix.mul_one]
      refine eq_of_pauliMat_eq_or_eq_neg ?_
      rcases h with h | h
      · left
        rw [← key (pauliMat i), h, key]
      · right
        rw [← key (pauliMat i), h, Matrix.mul_neg, Matrix.neg_mul, key]
    subst hii₀
    exact hi₀ q hq
  have hu1 : V' q * (V' q)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (hV'.unitary q)
  have hu2 : (V' q)ᴴ * V' q = 1 := Matrix.mem_unitaryGroup_iff'.1 (hV'.unitary q)
  have hσ : ∀ i' : Fin 3, V' q * frameOp a' V' i' q * (V' q)ᴴ = pauliMat i' := by
    intro i'
    simp only [frameOp, hq', ite_false]
    calc V' q * ((V' q)ᴴ * pauliMat i' * V' q) * (V' q)ᴴ =
          V' q * (V' q)ᴴ * pauliMat i' * (V' q * (V' q)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliMat i' := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
  have hR : IsReflection (V' q * g q * (V' q)ᴴ) := by
    have h := (isReflection_frameOp hV.unitary i hq).conj (W := (V' q)ᴴ)
      (by rwa [conjTranspose_conjTranspose])
    rwa [conjTranspose_conjTranspose] at h
  rw [← hgq]
  refine hR.eq_pauliMat_of_commute_or_anticommute fun i' => ?_
  have h := conj_commute_or_anticommute hu2
    (frameOp_conjTranspose_and_mul_self hV'.unitary i' q).2 (hcomm i')
  rwa [hσ] at h

/-- The `x` exponent of the Pauli matrix `pauliMat j`. -/
def xOf (j : Fin 3) : F2 := if j = 2 then 0 else 1

/-- The `z` exponent of the Pauli matrix `pauliMat j`. -/
def zOf (j : Fin 3) : F2 := if j = 0 then 0 else 1

/-- The phase exponent of the Pauli matrix `pauliMat j`. -/
def kOf (j : Fin 3) : ZMod 4 := if j = 1 then 1 else 0

/-- Each Pauli matrix is a power of `i` times `X^x Z^z`. -/
theorem pauliMat_eq_smul_xzMat (j : Fin 3) :
    pauliMat j = Pauli.phaseChar (kOf j) • xzMat (xOf j) (zOf j) := by
  fin_cases j <;> simp [pauliMat, sigmaX, sigmaY, sigmaZ, kOf, xOf, zOf]

/-- The negative of each Pauli matrix is a power of `i` times `X^x Z^z`. -/
theorem neg_pauliMat_eq_smul_xzMat (j : Fin 3) :
    -pauliMat j = Pauli.phaseChar (kOf j + 2) • xzMat (xOf j) (zOf j) := by
  rw [AddChar.map_add_eq_mul, Pauli.phaseChar_two, mul_neg_one, neg_smul,
    pauliMat_eq_smul_xzMat]

/-- The matrix of the Pauli operator with exponents `x`, `z` and phase `∑ q, k q` is the product
of the one-qubit matrices `i^(k q) X^(x q) Z^(z q)`. -/
theorem toMatrix_mk (k : Fin 5 → ZMod 4) (x z : Fin 5 → F2) :
    Pauli.toMatrix (⟨x, z, ∑ q, k q⟩ : Pauli (Fin 5)) =
      piKron fun q => Pauli.phaseChar (k q) • xzMat (x q) (z q) := by
  rw [FaceDistillation.toMatrix_eq_smul_piKron, SteaneTransversal.piKron_smul,
    AddChar.map_sum_eq_prod]

/-- A product of one-qubit matrices that is `1` at the qubit `a` and a Pauli matrix up to sign
at every other qubit is the matrix of a Pauli operator with support the complement of `a`,
whose letter at each qubit `q ≠ a` is that of the Pauli matrix there. -/
theorem exists_pauli_of_letters (a : Fin 5) (m : Fin 5 → Matrix F2 F2 ℂ) (hma : m a = 1)
    (hm : ∀ q, q ≠ a → ∃ j, m q = pauliMat j ∨ m q = -pauliMat j) :
    ∃ P : Pauli (Fin 5), Pauli.toMatrix P = piKron m ∧ P.support = Finset.univ.erase a ∧
      ∀ q j, q ≠ a → (m q = pauliMat j ∨ m q = -pauliMat j) → P.x q = xOf j ∧ P.z q = zOf j := by
  have hl : ∀ q, ∃ t : ZMod 4 × F2 × F2, m q = Pauli.phaseChar t.1 • xzMat t.2.1 t.2.2 ∧
      (q = a → t.2.1 = 0 ∧ t.2.2 = 0) ∧
      (q ≠ a → ∀ j, (m q = pauliMat j ∨ m q = -pauliMat j) → t.2.1 = xOf j ∧ t.2.2 = zOf j) := by
    intro q
    by_cases hq : q = a
    · subst hq
      refine ⟨(0, 0, 0), ?_, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
      simp [hma, xzMat_zero_zero]
    · obtain ⟨j, hj⟩ := hm q hq
      have hu : ∀ j', (m q = pauliMat j' ∨ m q = -pauliMat j') → xOf j = xOf j' ∧
          zOf j = zOf j' := by
        intro j' hj'
        have : j = j' := by
          refine eq_of_pauliMat_eq_or_eq_neg ?_
          rcases hj with h | h <;> rcases hj' with h' | h'
          · exact Or.inl (h.symm.trans h')
          · exact Or.inr (h.symm.trans h')
          · exact Or.inr (by rw [← neg_neg (pauliMat j), ← h, h'])
          · exact Or.inl (neg_injective (h.symm.trans h'))
        subst this; exact ⟨rfl, rfl⟩
      rcases hj with h | h
      · exact ⟨(kOf j, xOf j, zOf j), by rw [h, pauliMat_eq_smul_xzMat], fun h' => absurd h' hq,
          fun _ => hu⟩
      · exact ⟨(kOf j + 2, xOf j, zOf j), by rw [h, neg_pauliMat_eq_smul_xzMat],
          fun h' => absurd h' hq, fun _ => hu⟩
  choose t ht using hl
  refine ⟨⟨fun q => (t q).2.1, fun q => (t q).2.2, ∑ q, (t q).1⟩, ?_, ?_, ?_⟩
  · rw [toMatrix_mk]
    exact congrArg piKron (funext fun q => ((ht q).1).symm)
  · ext q
    simp only [GenPauli.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hq : q = a
    · simp [hq, ((ht a).2.1 rfl).1, ((ht a).2.1 rfl).2]
    · obtain ⟨j, hj⟩ := hm q hq
      obtain ⟨h1, h2⟩ := (ht q).2.2 hq j hj
      simp only [h1, h2, ne_eq, hq, not_false_eq_true, iff_true]
      fin_cases j <;> simp [xOf, zOf]
  · intro q j hq hj
    exact (ht q).2.2 hq j hj

/-- **Common frames.** A five-qubit code with a frame at every qubit is carried by a unitary
on each qubit to a code that is fixed, for every qubit `a`, by three different Pauli operators
whose support is the complement of `a`. -/
theorem exists_pauli_frames (Q : QCode (Fin 5 → F2)) (V : Fin 5 → Fin 5 → Matrix F2 F2 ℂ)
    (hV : ∀ a, IsFrameAt Q a (V a)) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ a : Fin 5, ∃ P : Fin 3 → Pauli (Fin 5), Function.Injective P ∧
        ∀ i, P i ∈ QCode.pauliStabilizer (QCode.localUnitary U Q) ∧
          (P i).support = Finset.univ.erase a := by
  set U : Fin 5 → Matrix F2 F2 ℂ := fun q => V (q + 1) q
  have hU : ∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ := fun q => (hV (q + 1)).unitary q
  have hU1 : ∀ q, U q * (U q)ᴴ = 1 := fun q => Matrix.mem_unitaryGroup_iff.1 (hU q)
  have hU2 : ∀ q, (U q)ᴴ * U q = 1 := fun q => Matrix.mem_unitaryGroup_iff'.1 (hU q)
  have hsucc : ∀ q : Fin 5, q ≠ q + 1 := by decide
  refine ⟨U, hU, fun a => ?_⟩
  have hm : ∀ i : Fin 3, ∃ P : Pauli (Fin 5),
      Pauli.toMatrix P = piKron (fun q => U q * frameOp a (V a) i q * (U q)ᴴ) ∧
      P.support = Finset.univ.erase a ∧
      ∀ q j, q ≠ a → (U q * frameOp a (V a) i q * (U q)ᴴ = pauliMat j ∨
        U q * frameOp a (V a) i q * (U q)ᴴ = -pauliMat j) → P.x q = xOf j ∧ P.z q = zOf j := by
    intro i
    refine exists_pauli_of_letters a _ (by simp [frameOp, hU1]) fun q hq => ?_
    by_cases haq : a = q + 1
    · refine ⟨i, Or.inl ?_⟩
      have hu := hU1 q
      simp only [U, ← haq, frameOp, hq, ite_false] at hu ⊢
      calc V a q * ((V a q)ᴴ * pauliMat i * V a q) * (V a q)ᴴ =
            V a q * (V a q)ᴴ * pauliMat i * (V a q * (V a q)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = pauliMat i := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    · have h := (hV a).exists_pauliMat_conj (hV (q + 1)) haq hq (hsucc q) i
      simpa only [frameOp, hq, ite_false] using h
  choose P hPm hPs hPl using hm
  refine ⟨P, fun i i' hii' => ?_, fun i => ⟨?_, hPs i⟩⟩
  · set q₀ := a - 1
    have hq₀ : q₀ + 1 = a := sub_add_cancel a 1
    have hq₀a : q₀ ≠ a := fun h => hsucc q₀ (h.trans hq₀.symm)
    have hlet : ∀ i : Fin 3, U q₀ * frameOp a (V a) i q₀ * (U q₀)ᴴ = pauliMat i := by
      intro i
      have hu := hU1 q₀
      simp only [U, hq₀, frameOp, hq₀a, ite_false] at hu ⊢
      calc V a q₀ * ((V a q₀)ᴴ * pauliMat i * V a q₀) * (V a q₀)ᴴ =
            V a q₀ * (V a q₀)ᴴ * pauliMat i * (V a q₀ * (V a q₀)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = pauliMat i := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨hx, hz⟩ := hPl i q₀ i hq₀a (Or.inl (hlet i))
    obtain ⟨hx', hz'⟩ := hPl i' q₀ i' hq₀a (Or.inl (hlet i'))
    rw [hii'] at hx hz
    have e1 := hx.symm.trans hx'
    have e2 := hz.symm.trans hz'
    fin_cases i <;> fin_cases i' <;> simp_all [xOf, zOf]
  · rw [QCode.mem_pauliStabilizer]
    rintro ψ ⟨φ, hφ, rfl⟩
    have hconj : piKron (fun q => U q * frameOp a (V a) i q * (U q)ᴴ) =
        piKron U * piKron (frameOp a (V a) i) * (piKron U)ᴴ := by
      rw [piKron_conjTranspose, piKron_mul, piKron_mul]
    have hUU : (piKron U)ᴴ * piKron U = 1 := by
      rw [piKron_conjTranspose, piKron_mul]
      simp only [hU2, piKron_one]
    simp only [Matrix.mulVecLin_apply, hPm, hconj,
      Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc _ _ (piKron U), hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      (hV a).fix i φ hφ]

/-- **The counting step.** A five-qubit code of dimension two that is fixed, for every qubit
`a`, by three different Pauli operators whose support is the complement of `a`, is a stabilizer
code: its stabilizer has at least sixteen elements, so the space it fixes has dimension at most
two. -/
theorem isStabilizerCode_of_pauli_frames (Q : QCode (Fin 5 → F2)) (hK : finrank ℂ Q = 2)
    (hP : ∀ a : Fin 5, ∃ P : Fin 3 → Pauli (Fin 5), Function.Injective P ∧
      ∀ i, P i ∈ QCode.pauliStabilizer Q ∧ (P i).support = Finset.univ.erase a) :
    QCode.IsStabilizerCode Q := by
  choose P hPi hP using hP
  have hQ : Q ≠ ⊥ := by
    rintro rfl
    simp at hK
  set S := QCode.stabCode Q hQ
  have hle : Q ≤ S.codeSpace := QCode.le_fixedSpace_pauliStabilizer Q
  have hsupp1 : (1 : Pauli (Fin 5)).support = ∅ := by
    simp [GenPauli.support_def]
  let f : Option (Fin 5 × Fin 3) → S := fun o => match o with
    | none => 1
    | some (a, i) => ⟨P a i, (hP a i).1⟩
  have hf : Function.Injective f := by
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h
    · rfl
    · have h' := congrArg (fun T : S => (T : Pauli (Fin 5)).support) h
      simp only [f, OneMemClass.coe_one, hsupp1, (hP b j).2] at h'
      exact absurd h'.symm (Finset.Nonempty.ne_empty ⟨b + 1, by simp⟩)
    · have h' := congrArg (fun T : S => (T : Pauli (Fin 5)).support) h
      simp only [f, OneMemClass.coe_one, hsupp1, (hP a i).2] at h'
      exact absurd h' (Finset.Nonempty.ne_empty ⟨a + 1, by simp⟩)
    · have h' := congrArg (fun T : S => (T : Pauli (Fin 5)).support) h
      simp only [f, (hP a i).2, (hP b j).2] at h'
      have hab : a = b := by
        by_contra hab
        have : b ∈ Finset.univ.erase a := by simp [Ne.symm hab]
        rw [h'] at this
        simp at this
      subst hab
      have := congrArg Subtype.val h
      simp only [f] at this
      rw [hPi a this]
  have hcard : 16 ≤ Nat.card S := by
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  have hm := S.finrank_codeSpace_mul_card
  simp only [Fintype.card_fin] at hm
  have hd : finrank ℂ S.codeSpace ≤ finrank ℂ Q := by
    rw [hK]
    by_contra hlt
    push Not at hlt
    have : 3 * 16 ≤ finrank ℂ S.codeSpace * Nat.card S := Nat.mul_le_mul hlt hcard
    omega
  exact ⟨S, (Submodule.eq_of_le_of_finrank_le hle hd).symm⟩

/-- **Every `((5, 2, 3))` code is a stabilizer code up to a unitary on each qubit** (the step
of the uniqueness of the five-qubit code, Gottesman, Section 8.2.2, p. 134, for codes that are
not assumed to be stabilizer codes). -/
theorem exists_localUnitary_isStabilizerCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      QCode.IsStabilizerCode (QCode.localUnitary U Q) := by
  choose V hV using fun a => exists_isFrameAt Q h a
  obtain ⟨U, hU, hP⟩ := exists_pauli_frames Q V hV
  refine ⟨U, hU, isStabilizerCode_of_pauli_frames _ ?_ hP⟩
  have hE : QCode.IsEquivalent Q (QCode.localUnitary U Q) := ⟨1, U, hU, by simp⟩
  rw [hE.finrank_eq, h.finrank_eq]

end FiveQubit513
