/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationHilbert
import FTQCLean.FT.FaultCriterion.TCount
import FTQCLean.FT.VerifiedCat.NoisyInput
import FTQCLean.Stabilizer.Generators

/-!
# Circuits whose fault distance is that of their code on the T gates

The second part of Theorem 22 of arXiv:2611.24852. Let `C` be a stabilizer code on `t` qubits that
collapses every `Z` error of weight below `d` on `|χ⟩ = |T⟩^{⊗ t}`: the projection of the state with
the error onto `C` is a multiple of the projection of `|χ⟩`. There is a circuit with `t` gates `T`
that prepares the encoded state `Π_C |χ⟩` and tolerates `d - 1` faults.

The circuit prepares `|χ⟩` and measures once every generator of a basis of `C`, with a cat state
whose qubits are compared once, on all pairs. The ideal decoder of `C` follows. The gates of the
measurements are Clifford gates (`letterGate`), so the only gates outside the Clifford group are
the `t` gates of the preparation.

The faults are those of `FT/VerifiedCat`: an arbitrary operator on the qubits of every location,
also one that is not a Pauli operator, and every outcome of the measurements. Faults in the
preparation are operators on the qubits where they occur. The paper repeats the comparison of the
cat `d - 1` times, with parities on the edges of a connected graph; here one comparison on all pairs
is enough.

## Main statements

* `FaultCriterion.collapse_of_supported`: the collapse of all errors on few qubits.
* `FaultCriterion.rounds_collapse`: measurements of stabilizers with verified cats keep the
  collapse.
* `FaultCriterion.exists_pauliCheck`: a verified cat for every Hermitian Pauli operator.
* `FaultCriterion.exists_distillation_circuit`: the circuit for a code.
* `FaultCriterion.fifteen_gates`: `15` gates `T` and fault distance `3`, from the
  `[[15, 1, 3]]` code of Bravyi and Kitaev.
-/

open Matrix Pauli

namespace FaultCriterion

open VerifiedCat (AnyCheck Rounds Check reach slice input xpow hadamard patCheck)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Collapse under operators on few qubits -/

/-- If a code collapses the Pauli errors of weight below `d`, it collapses all operators on fewer
than `d` qubits. -/
theorem collapse_of_supported (C : StabCode ι) {χ w : (ι → F2) → ℂ} {t : ℕ}
    (h : ∀ P : Pauli ι, P.weight ≤ t → ∃ z : ℂ,
      C.projector *ᵥ (toMatrix P *ᵥ w) = z • (C.projector *ᵥ χ))
    {O : Matrix (ι → F2) (ι → F2) ℂ} {T : Finset ι}
    (hO : O.IsSupportedOn (X := fun _ : ι => F2) T) (hT : T.card ≤ t) :
    ∃ z : ℂ, C.projector *ᵥ (O *ᵥ w) = z • (C.projector *ᵥ χ) := by
  have hmem : O ∈ Submodule.span ℂ (toMatrix '' {P : Pauli ι | P.weight ≤ t}) := by
    rw [span_toMatrix_weight_le]
    exact hO.mem_siteErrors hT
  clear hO hT
  induction hmem using Submodule.span_induction with
  | mem _ hP =>
    obtain ⟨P, hP, rfl⟩ := hP
    exact h P hP
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a + b, by rw [Matrix.add_mulVec, Matrix.mulVec_add, ha, hb, add_smul]⟩
  | smul c A _ hA =>
    obtain ⟨a, ha⟩ := hA
    exact ⟨c * a, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ha, smul_smul]⟩

/-- `Collapses C χ d e w`: with `e` faults used, the code collapses every operator on `r` qubits
applied to `w`, if `e + r < d`. -/
def Collapses (C : StabCode ι) (χ : (ι → F2) → ℂ) (d e : ℕ) (w : (ι → F2) → ℂ) : Prop :=
  ∀ (T : Finset ι) (O : Matrix (ι → F2) (ι → F2) ℂ), e + T.card < d →
    O.IsSupportedOn (X := fun _ : ι => F2) T →
      ∃ z : ℂ, C.projector *ᵥ (O *ᵥ w) = z • (C.projector *ᵥ χ)

theorem Collapses.mono {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e e' : ℕ} {w : (ι → F2) → ℂ}
    (h : Collapses C χ d e w) (he : e ≤ e') : Collapses C χ d e' w :=
  fun T O hT hO => h T O (by omega) hO

/-- An operator on `r` qubits uses `r` faults. -/
theorem Collapses.of_reach {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e : ℕ} {v w : (ι → F2) → ℂ}
    (h : Collapses C χ d e v) {S : Finset ι} (hw : w ∈ reach S v) :
    Collapses C χ d (e + S.card) w := by
  intro T O hT hO
  obtain ⟨O', hO', rfl⟩ := hw
  have h1 : O.IsSupportedOn (X := fun _ : ι => F2) (T ∪ S) := hO.mono Finset.subset_union_left
  have h2 : O'.IsSupportedOn (X := fun _ : ι => F2) (T ∪ S) := hO'.mono Finset.subset_union_right
  have hcard : e + (T ∪ S).card < d := by
    have := Finset.card_union_le T S
    omega
  obtain ⟨z, hz⟩ := h (T ∪ S) (O * O') hcard (h1.mul h2)
  exact ⟨z, by rw [Matrix.mulVec_mulVec v O O', hz]⟩

theorem Collapses.add {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e : ℕ} {v w : (ι → F2) → ℂ}
    (hv : Collapses C χ d e v) (hw : Collapses C χ d e w) : Collapses C χ d e (v + w) := by
  intro T O hT hO
  obtain ⟨a, ha⟩ := hv T O hT hO
  obtain ⟨b, hb⟩ := hw T O hT hO
  exact ⟨a + b, by rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb, add_smul]⟩

theorem Collapses.smul {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e : ℕ} {v : (ι → F2) → ℂ}
    (hv : Collapses C χ d e v) (c : ℂ) : Collapses C χ d e (c • v) := by
  intro T O hT hO
  obtain ⟨a, ha⟩ := hv T O hT hO
  exact ⟨c * a, by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ha, smul_smul]⟩

/-- A stabilizer of the code uses no fault. -/
theorem Collapses.stabilizer {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e : ℕ} {v : (ι → F2) → ℂ}
    (h : Collapses C χ d e v) {G : Pauli ι} (hG : G ∈ C) :
    Collapses C χ d e (toMatrix G *ᵥ v) := by
  intro T O hT hO
  refine collapse_of_supported C (t := T.card) (fun P hP => ?_) hO le_rfl
  obtain ⟨z, hz⟩ := h P.support (toMatrix P) (by
    have : P.support.card ≤ T.card := hP
    omega) (isSupportedOn_toMatrix P)
  have hCG : C.projector * toMatrix G = C.projector := by
    have h2 := congrArg Matrix.conjTranspose (toMatrix_mul_projector C (inv_mem hG))
    rwa [Matrix.conjTranspose_mul, C.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix,
      conjTranspose_toMatrix, inv_inv, ← C.projector_eq_projMatrix] at h2
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp G.toSymp) with hf | hf
  · refine ⟨z, ?_⟩
    rw [Matrix.mulVec_mulVec _ (toMatrix P), toMatrix_mul_eq_iff.2 hf,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCG, ← Matrix.mulVec_mulVec, hz]
  · refine ⟨-z, ?_⟩
    rw [Matrix.mulVec_mulVec _ (toMatrix P), toMatrix_mul_eq_neg_iff.2 hf,
      Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCG, ← Matrix.mulVec_mulVec, hz, neg_smul]

/-! ### Measurements with verified cats -/

omit [DecidableEq ι] in
theorem slice_input_add {E : Type} [Fintype E] [DecidableEq ι] [DecidableEq E]
    (K : Matrix (VerifiedCat.Site ι E → F2) (VerifiedCat.Site ι E → F2) ℂ) (v w : (ι → F2) → ℂ)
    (m : ι ⊕ E → F2) :
    slice (K *ᵥ input (v + w)) m = slice (K *ᵥ input v) m + slice (K *ᵥ input w) m := by
  have h : (input (v + w) : (VerifiedCat.Site ι E → F2) → ℂ) = input v + input w := by
    funext σ
    by_cases hσ : σ ∘ Sum.inr = 0 <;> simp [input, hσ]
  rw [h, Matrix.mulVec_add]
  rfl

/-- One measurement of a stabilizer of the code, with a cat verified on all pairs of its support.
The state is split into eigenvectors of the measured operator, and the invariant of
`FT/VerifiedCat` is used for each part. -/
theorem collapses_check {C : StabCode ι} {χ : (ι → F2) → ℂ} {d e s : ℕ} {v : (ι → F2) → ℂ}
    (h : Collapses C χ d e v) (c : AnyCheck ι) {G : Pauli ι} (hG : G ∈ C)
    (hcG : c.check.measured = toMatrix G)
    (hpair : ∀ u ∈ c.check.supp, ∀ v ∈ c.check.supp, u ≠ v → c.check.Paired u v)
    {K : Matrix (VerifiedCat.Site ι c.E → F2) (VerifiedCat.Site ι c.E → F2) ℂ}
    (hK : c.check.Run c.check.circuit s K) (m : ι ⊕ c.E → F2) :
    Collapses C χ d (e + s) (slice (K *ᵥ input v) m) := by
  obtain ⟨S, hS, hKS⟩ := hK.exists_runOn
  set M := c.check.measured with hM
  have hMM : M * M = 1 := Check.measured_mul_self c.check
  have key : ∀ (z : ℂ) (u : (ι → F2) → ℂ), M *ᵥ u = z • u → Collapses C χ d e u →
      Collapses C χ d (e + s) (slice (K *ᵥ input u) m) := by
    intro z u hu hcu
    have h1 := c.check.slice_mem_reach (C := Sᶜ) (ψ := u) (v := u) disjoint_compl_left hKS
      (fun x hx => ?_) hu (VerifiedCat.self_mem_reach _ _) m
    · rw [compl_compl] at h1
      exact (hcu.of_reach h1).mono (by omega)
    · by_cases hne : ∃ q₀ ∈ Sᶜ, q₀ ∈ c.check.supp
      · obtain ⟨q₀, hq₀, hs₀⟩ := hne
        refine ⟨x q₀, fun q hq hqs => ?_⟩
        by_cases hqq : q = q₀
        · rw [hqq]
        · rw [Finset.mem_compl] at hq hq₀
          obtain ⟨e, he | he⟩ := hpair q hqs q₀ hs₀ hqq
          · simpa [he] using hx e (by simpa [he] using hq) (by simpa [he] using hq₀)
          · simpa [he] using (hx e (by simpa [he] using hq₀) (by simpa [he] using hq)).symm
      · exact ⟨0, fun q hq hqs => absurd ⟨q, hq, hqs⟩ hne⟩
  have hMv : Collapses C χ d e (M *ᵥ v) := by rw [hcG]; exact h.stabilizer hG
  have hsplit : v = (2⁻¹ : ℂ) • (v + M *ᵥ v) + (2⁻¹ : ℂ) • (v + (-1 : ℂ) • (M *ᵥ v)) := by module
  have hMMv : M *ᵥ (M *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  rw [hsplit, slice_input_add]
  refine (key 1 _ ?_ ((h.add hMv).smul _)).add (key (-1) _ ?_ ((h.add (hMv.smul _)).smul _))
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, hMMv, one_smul, add_comm]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hMMv]
    module

/-- Checks of stabilizers of a code, with cats verified on all pairs. -/
def MeasuresCode (C : StabCode ι) (c : AnyCheck ι) : Prop :=
  (∃ G ∈ C, c.check.measured = toMatrix G) ∧
    ∀ u ∈ c.check.supp, ∀ v ∈ c.check.supp, u ≠ v → c.check.Paired u v

/-- **Measurements of stabilizers with verified cats keep the collapse**, for all outcomes. -/
theorem rounds_collapse {C : StabCode ι} {χ : (ι → F2) → ℂ} {d : ℕ} {cs : List (AnyCheck ι)} {s : ℕ}
    {v w : (ι → F2) → ℂ} (hrun : Rounds cs s v w) (hcs : ∀ c ∈ cs, MeasuresCode C c) :
    ∀ {e : ℕ}, Collapses C χ d e v → Collapses C χ d (e + s) w := by
  induction hrun with
  | nil v => exact fun h => h
  | @cons c cs s s' K v w m hK _ ih =>
    intro e h
    obtain ⟨⟨G, hG, hcG⟩, hpair⟩ := hcs c List.mem_cons_self
    rw [← add_assoc]
    exact ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
      (collapses_check h c hG hcG hpair hK m)

/-! ### A verified cat for every Pauli operator -/

/-- `Z` on one qubit. -/
def zGate : Matrix F2 F2 ℂ := Matrix.of fun i j => if i = j then (-1 : ℂ) ^ i.val else 0

/-- The phase gate `diag (1, i)`. -/
noncomputable def sGate : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = j then Complex.I ^ i.val else 0

/-- The Clifford gate that turns `X` into the letter with the bits `x`, `z`, with the sign `s`: a
product of `H`, the phase gate, `X` and `Z`. -/
noncomputable def letterGate (x z s : F2) : Matrix F2 F2 ℂ :=
  (if s = 1 then (if x = 1 then zGate else xpow 1) else 1) *
    if x = 1 then (if z = 1 then sGate else 1) else hadamard

/-- The Hermitian letter with the bits `x`, `z`, with the sign `s`. -/
noncomputable def letter (x z s : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = j + x then F2.sign ℂ s * Complex.I ^ (x.val * z.val) * F2.sign ℂ (z *
    j) else 0

theorem zGate_unitary : zGate * zGateᴴ = 1 := by
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [zGate, Matrix.mul_apply, conjTranspose_apply, ZMod.val_one]

theorem sGate_unitary : sGate * sGateᴴ = 1 := by
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [sGate, Matrix.mul_apply, conjTranspose_apply, ZMod.val_one]

theorem xpow_unitary : xpow 1 * (xpow 1)ᴴ = 1 := by
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [xpow, Matrix.mul_apply, conjTranspose_apply,
      show (1 : F2) + 1 = 0 from rfl]

theorem mul_unitary {A B : Matrix F2 F2 ℂ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    (A * B) * (A * B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

theorem letterGate_unitary (x z s : F2) : letterGate x z s * (letterGate x z s)ᴴ = 1 := by
  refine mul_unitary ?_ ?_
  · split_ifs
    exacts [zGate_unitary, xpow_unitary, by simp]
  · split_ifs
    exacts [sGate_unitary, by simp, VerifiedCat.hadamard_unitary]

theorem letterGate_conj {x z : F2} (h : ¬(x = 0 ∧ z = 0)) (s : F2) :
    letterGate x z s * xpow 1 * (letterGate x z s)ᴴ = letter x z s := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  -- the letter before the sign
  have h0 : ∀ U A : Matrix F2 F2 ℂ, (A * U) * xpow 1 * (A * U)ᴴ = A * (U * xpow 1 * Uᴴ) * Aᴴ :=
    fun U A => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hz : hadamard * xpow 1 * hadamardᴴ = letter 0 1 0 := by
    rw [VerifiedCat.hadamard_conj]
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> simp [letter, ZMod.val_one]
  have hx : (1 : Matrix F2 F2 ℂ) * xpow 1 * 1ᴴ = letter 1 0 0 := by
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> simp [letter, xpow, h2]
  have hy : sGate * xpow 1 * sGateᴴ = letter 1 1 0 := by
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      simp [letter, xpow, sGate, h2, Matrix.mul_apply, F2.sum_eq, conjTranspose_apply,
        ZMod.val_one]
  have hsX : xpow 1 * letter 0 1 0 * (xpow 1)ᴴ = letter 0 1 1 := by
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      simp [letter, xpow, h2, Matrix.mul_apply, conjTranspose_apply]
  have hsZ : ∀ z : F2, zGate * letter 1 z 0 * zGateᴴ = letter 1 z 1 := by
    intro z
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
      simp [letter, zGate, h2, Matrix.mul_apply, F2.sum_eq, conjTranspose_apply,
        ZMod.val_one]
  rw [letterGate, h0]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp_all

/-- A Hermitian Pauli matrix is a product of letters. -/
theorem toMatrix_herm_eq (v : Symp ι F2) :
    toMatrix (herm v) = piKron fun q => letter (Symp.x v q) (Symp.z v q) 0 := by
  ext t s
  rw [Pauli.toMatrix_apply, piKron_apply]
  have hI : Complex.I ^ (herm v).phase.val =
      ∏ q, Complex.I ^ ((Symp.x v q).val * (Symp.z v q).val) := by
    have h1 : Complex.I ^ (herm v).phase.val = Complex.I ^ numY v := by
      rw [herm_phase, ZMod.val_natCast, ← Complex.I_pow_eq_pow_mod]
    rw [h1, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [numY, Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (if Symp.x v q = 1 ∧ Symp.z v q = 1 then 1 else 0) = _
    rcases F2.eq_zero_or_eq_one (Symp.x v q) with h | h <;>
      rcases F2.eq_zero_or_eq_one (Symp.z v q) with h' | h' <;> simp [h, h', ZMod.val_one]
  have hs : ((-1 : ℂ)) ^ ((herm v).z ⬝ᵥ s).val = ∏ q, F2.sign ℂ (Symp.z v q * s q) := by
    change F2.sign ℂ (Symp.z v ⬝ᵥ s) = _
    rw [dotProduct]
    generalize (Finset.univ : Finset ι) = A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, F2.sign_add, ih]
  by_cases hts : t = s + Symp.x v
  · rw [herm_x, ite_eq_left hts, hI, hs, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    have : t q = s q + Symp.x v q := congrFun hts q
    simp [letter, this]
  · rw [herm_x, ite_eq_right hts]
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hts
    refine (Finset.prod_eq_zero (Finset.mem_univ q) ?_).symm
    have : t q ≠ s q + Symp.x v q := hq
    rw [letter, Matrix.of_apply, ite_eq_right this]

/-- A letter with a sign. -/
theorem letter_sign (x z s : F2) : letter x z s = F2.sign ℂ s • letter x z 0 := by
  ext i j
  by_cases h : i = j + x <;> simp [letter, h, mul_assoc]

theorem letter_zero : letter 0 0 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [letter]
  · simp [letter, h]

section Circuit

variable {κ : Type} [Fintype κ] [LinearOrder κ]

/-- The qubits on which a Pauli operator acts. -/
def pauliSupp (P : Pauli κ) : Finset κ := Finset.univ.filter fun q => ¬(P.x q = 0 ∧ P.z q = 0)

/-- The measurement of a Hermitian Pauli operator with the sign `s`, by a cat on its qubits in which
all pairs are compared once. The sign is put on the first qubit. -/
noncomputable def pauliCheck (P : Pauli κ) (hT : (pauliSupp P).Nonempty) (s : F2) : AnyCheck κ :=
  patCheck (pauliSupp P) hT {pauliSupp P}
    (fun q => letterGate (P.x q) (P.z q) (if q = (pauliSupp P).min' hT then s else 0))
    fun _ => letterGate_unitary _ _ _

/-- **A verified cat for every Hermitian Pauli operator** other than `1` and `-1`, with Clifford
gates. -/
theorem exists_pauliCheck {P : Pauli κ} (hP : P.IsHermitian) (hT : (pauliSupp P).Nonempty) :
    ∃ s : F2, (pauliCheck P hT s).check.measured = toMatrix P := by
  obtain ⟨s, hs⟩ := exists_sgn hP
  refine ⟨s, ?_⟩
  rw [hs, W, toMatrix_herm_eq, pauliCheck, VerifiedCat.patCheck_measured]
  have h1 : F2.sign ℂ s = ∏ q, if q = (pauliSupp P).min' hT then F2.sign ℂ s else 1 := by simp
  ext t u
  rw [Matrix.smul_apply, piKron_apply, piKron_apply, h1, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [GenPauli.x_toSymp, GenPauli.z_toSymp]
  by_cases hq : q ∈ pauliSupp P
  · rw [ite_eq_left hq, letterGate_conj (Finset.mem_filter.1 hq).2, letter_sign, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp
  · have hq' : P.x q = 0 ∧ P.z q = 0 := by simpa [pauliSupp] using hq
    have hm : q ≠ (pauliSupp P).min' hT := fun h => hq (h ▸ Finset.min'_mem _ _)
    rw [ite_eq_right hq, ite_eq_right hm, hq'.1, hq'.2, letter_zero, one_mul]

theorem pauliCheck_ideal (P : Pauli κ) (hT : (pauliSupp P).Nonempty) (s : F2) :
    (pauliCheck P hT s).Ideal :=
  VerifiedCat.patCheck_ideal fun _ hf => (Finset.mem_singleton.1 hf).subset

theorem pauliCheck_paired (P : Pauli κ) (hT : (pauliSupp P).Nonempty) (s : F2) :
    ∀ u ∈ (pauliCheck P hT s).check.supp, ∀ v ∈ (pauliCheck P hT s).check.supp, u ≠ v →
      (pauliCheck P hT s).check.Paired u v := fun _ hu _ hv huv =>
  VerifiedCat.patCheck_paired (Finset.mem_singleton_self _) hu hv huv

/-- The check without faults keeps every state with nonzero amplitude, for some outcome. -/
theorem pauliCheck_accept (P : Pauli κ) (hT : (pauliSupp P).Nonempty) (s : F2) :
    ∃ K m, ∃ a : ℂ, a ≠ 0 ∧ (pauliCheck P hT s).check.Run (pauliCheck P hT s).check.circuit 0 K ∧
      ∀ v, slice (K *ᵥ input v) m = a • (v + (pauliCheck P hT s).check.measured *ᵥ v) := by
  have hmem : ∀ q ∈ pauliSupp P, q ∈ (pauliSupp P).min' hT ::
      ((pauliSupp P).erase ((pauliSupp P).min' hT)).toList := fun q hq => by
    by_cases h : q = (pauliSupp P).min' hT <;> simp [h, hq]
  obtain ⟨a, ha0, ha⟩ := Check.std_ideal
    (fun q => letterGate (P.x q) (P.z q) (if q = (pauliSupp P).min' hT then s else 0))
    (fun _ => letterGate_unitary _ _ _)
    (fun e : VerifiedCat.Pairs {pauliSupp P} => e.val) 0
    ((pauliSupp P).min' hT) ((pauliSupp P).erase ((pauliSupp P).min' hT)).toList
    (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) (pauliSupp P) hmem Finset.univ.toList
    (Finset.nodup_toList _) (fun e => by simp) fun e => by
      obtain ⟨f, hf, h1, h2⟩ := e.property.2
      have hf' := (Finset.mem_singleton.1 hf).subset
      exact ⟨hmem _ (hf' h1), hmem _ (hf' h2)⟩
  refine ⟨_, 0, a 0, ha0 0 fun _ _ => rfl, Check.run_ideal _ _, fun v => ?_⟩
  have h1 := ha v 0
  simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_smul, implies_true] at h1
  exact h1

/-- The projector absorbs the ideal measurement of a stabilizer. -/
theorem projector_mulVec_add {C : StabCode κ} {G : Pauli κ} (hG : G ∈ C) (a : ℂ)
    (v : (κ → F2) → ℂ) : C.projector *ᵥ (a • (v + toMatrix G *ᵥ v)) =
      (a * 2) • (C.projector *ᵥ v) := by
  have hCG : C.projector * toMatrix G = C.projector := by
    have h2 := congrArg Matrix.conjTranspose (toMatrix_mul_projector C (inv_mem hG))
    rwa [Matrix.conjTranspose_mul, C.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix,
      conjTranspose_toMatrix, inv_inv, ← C.projector_eq_projMatrix] at h2
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hCG]
  module

/-- **The circuit for a code** (Theorem 22 of arXiv:2611.24852, second part, with one comparison of
each cat). Let the code `C` collapse on `χ` every Pauli error of weight below `d`. Then there is a
list of `C.rank` measurements of generators of `C`, with verified cats and Clifford gates, such that

* without faults, the circuit projects onto the code, and with `χ` as input it is kept with nonzero
  amplitude for some outcome;
* if fewer than `d` faults occur, `s₀` of them in the preparation of `χ` and `s` in the
  measurements, then for every outcome the ideal decoder of `C` returns a multiple of `Π_C χ`. -/
theorem exists_distillation_circuit {C : StabCode κ} {χ : (κ → F2) → ℂ} {d : ℕ}
    (hχ : ∀ P : Pauli κ, P.weight < d → ∃ z : ℂ,
      C.projector *ᵥ (toMatrix P *ᵥ χ) = z • (C.projector *ᵥ χ)) :
    ∃ cs : List (AnyCheck κ), cs.length = C.rank ∧ (∀ c ∈ cs, MeasuresCode C c) ∧
      (∀ c ∈ cs, ∀ q, ∃ x z s, c.check.U q = letterGate x z s) ∧
      (∀ v w, Rounds cs 0 v w → ∃ z : ℂ, w = z • (C.projector *ᵥ v)) ∧
      (∃ (w : (κ → F2) → ℂ) (z : ℂ), z ≠ 0 ∧ Rounds cs 0 χ w ∧ w = z • (C.projector *ᵥ χ)) ∧
      ∀ (s₀ s : ℕ) (v w : (κ → F2) → ℂ), s₀ + s < d →
        (∃ T : Finset κ, T.card ≤ s₀ ∧ v ∈ reach T χ) → Rounds cs s v w →
          ∃ z : ℂ, C.projector *ᵥ w = z • (C.projector *ᵥ χ) := by
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hMmem : ∀ i, M i ∈ C := fun i => hM.isGeneratedBy.mem i
  have hne : ∀ i, (pauliSupp (M i)).Nonempty := by
    intro i
    by_contra hempty
    have h0 : (M i).toSymp ≠ 0 := hM.isIndependent.ne_zero i
    apply h0
    have hq : ∀ q, (M i).x q = 0 ∧ (M i).z q = 0 := fun q => by
      by_contra hq
      exact hempty ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩⟩
    refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_)
    · rw [GenPauli.x_toSymp]; exact (hq q).1
    · rw [GenPauli.z_toSymp]; exact (hq q).2
  choose s hs using fun i => exists_pauliCheck (C.isHermitian (hMmem i)) (hne i)
  let ck : Fin C.rank → AnyCheck κ := fun i => pauliCheck (M i) (hne i) (s i)
  let cs := List.ofFn ck
  have hcs : ∀ c ∈ cs, ∃ i, c = ck i := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact ⟨i, rfl⟩
  have hmeas : ∀ c ∈ cs, MeasuresCode C c := fun c hc => by
    obtain ⟨i, rfl⟩ := hcs c hc
    exact ⟨⟨M i, hMmem i, hs i⟩, pauliCheck_paired _ _ _⟩
  have hid : ∀ c ∈ cs, c.Ideal := fun c hc => by
    obtain ⟨i, rfl⟩ := hcs c hc
    exact pauliCheck_ideal _ _ _
  -- the projection is not changed by measurements without faults
  have hproj : ∀ {l : List (AnyCheck κ)} {r : ℕ} {v w : (κ → F2) → ℂ}, Rounds l r v w → r = 0 →
      (∀ c ∈ l, c ∈ cs) → ∃ z : ℂ, C.projector *ᵥ w = z • (C.projector *ᵥ v) := by
    intro l r v w h
    induction h with
    | nil v => exact fun _ _ => ⟨1, (one_smul ℂ _).symm⟩
    | @cons c l r r' K v w m hK _ ih =>
      intro hr hl
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ r' = 0 := by omega
      obtain ⟨z, hz⟩ := ih rfl fun c' h' => hl c' (List.mem_cons_of_mem _ h')
      have hc := hl c List.mem_cons_self
      obtain ⟨a, ha⟩ := hid c hc K v m hK
      obtain ⟨⟨G, hG, hcG⟩, -⟩ := hmeas c hc
      rw [ha, hcG, projector_mulVec_add hG, smul_smul] at hz
      exact ⟨_, hz⟩
  have hcode : ∀ v w, Rounds cs 0 v w → C.projector *ᵥ w = w := by
    intro v w h
    have hfix := h.fixed hid fun c hc c' hc' => by
      obtain ⟨⟨G, hG, hcG⟩, -⟩ := hmeas c hc
      obtain ⟨⟨G', hG', hcG'⟩, -⟩ := hmeas c' hc'
      rw [hcG, hcG']
      exact (C.commute hG hG').map toMatrix
    have hw : w ∈ C.codeSpace := by
      refine hM.isGeneratedBy.mem_codeSpace_iff.2 fun i => ?_
      rw [← hs i]
      exact hfix (ck i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [C.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_of_mem _ hw
  have hkeep : ∀ l : List (AnyCheck κ), (∀ c ∈ l, c ∈ cs) → ∀ v : (κ → F2) → ℂ,
      ∃ (w : (κ → F2) → ℂ) (z : ℂ), z ≠ 0 ∧ Rounds l 0 v w ∧
        C.projector *ᵥ w = z • (C.projector *ᵥ v) := by
    intro l
    induction l with
    | nil => exact fun _ v => ⟨v, 1, one_ne_zero, .nil v, (one_smul ℂ _).symm⟩
    | cons c l ih =>
      intro hl v
      have hc := hl c List.mem_cons_self
      obtain ⟨⟨G, hG, hcG⟩, -⟩ := hmeas c hc
      obtain ⟨K, m, a, ha0, hK, ha⟩ : ∃ K m, ∃ a : ℂ, a ≠ 0 ∧ c.check.Run c.check.circuit 0 K ∧
          ∀ v, slice (K *ᵥ input v) m = a • (v + c.check.measured *ᵥ v) := by
        obtain ⟨i, rfl⟩ := hcs c hc
        exact pauliCheck_accept _ _ _
      obtain ⟨w, z, hz0, hw, hz⟩ := ih (fun c' h' => hl c' (List.mem_cons_of_mem _ h'))
        (slice (K *ᵥ input v) m)
      refine ⟨w, z * (a * 2), mul_ne_zero hz0 (mul_ne_zero ha0 two_ne_zero), .cons m hK hw, ?_⟩
      rw [hz, ha, hcG, projector_mulVec_add hG, smul_smul]
  refine ⟨cs, List.length_ofFn, hmeas, fun c hc q => ?_, fun v w h => ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hcs c hc
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨z, hz⟩ := hproj h rfl fun _ h => h
    exact ⟨z, by rw [← hz, hcode v w h]⟩
  · obtain ⟨w, z, hz0, hw, hz⟩ := hkeep cs (fun _ h => h) χ
    exact ⟨w, z, hz0, hw, by rw [← hz, hcode χ w hw]⟩
  · rintro s₀ s v w hs' ⟨T, hT, hv⟩ hrun
    have h0 : Collapses C χ d 0 χ := fun T O hT hO =>
      collapse_of_supported C (t := T.card) (fun P hP => hχ P (by omega)) hO le_rfl
    have h1 : Collapses C χ d s₀ v := (h0.of_reach hv).mono (by omega)
    have h2 := rounds_collapse hrun hmeas h1
    obtain ⟨z, hz⟩ := h2 ∅ 1 (by simpa using hs') (Matrix.isSupportedOn_one ∅)
    exact ⟨z, by rwa [Matrix.one_mulVec] at hz⟩

end Circuit

/-! ### Fifteen gates -/

section Fifteen

open QRM15 DistillationHilbert GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

theorem magicStateT_ne_zero (b : F2) : magicStateT b ≠ 0 := by
  have h2 : MagicTwirl.invSqrt2 ≠ 0 := by
    rw [MagicTwirl.invSqrt2]
    exact inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne')
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [MagicTwirl.magicStateT_zero]
    exact mul_ne_zero (inv_ne_zero MagicTwirl.tPhase_ne_zero) h2
  · rw [MagicTwirl.magicStateT_one]
    exact mul_ne_zero MagicTwirl.tPhase_ne_zero h2

/-- The projection of fifteen `T` states onto the code. -/
theorem projector_mulVec_magicState :
    QRM15.toStabCode.projector *ᵥ magicState (Clifford.transversalT Q15) =
      (32 : ℂ)⁻¹ • (Clifford.transversalT Q15 *ᵥ (encoder *ᵥ ketPlus)) := by
  classical
  have h0 := projector_mulVec_ofZ_magicState 0
  rwa [ite_eq_left (Submodule.zero_mem _), show (Pauli.ofZ 0 : Pauli Q15) = 1 from rfl, map_one,
    Matrix.one_mulVec, Matrix.one_mulVec] at h0

/-- The `[[15, 1, 3]]` code collapses every Pauli error on at most two of fifteen `T` states. -/
theorem fifteen_collapse {P : Pauli Q15} (hP : P.weight < 3) : ∃ z : ℂ,
    QRM15.toStabCode.projector *ᵥ (toMatrix P *ᵥ magicState (Clifford.transversalT Q15)) =
      z • (QRM15.toStabCode.projector *ᵥ magicState (Clifford.transversalT Q15)) := by
  classical
  have hres : magicState (Clifford.transversalT Q15) = resource fun _ => magicStateT :=
    magicState_transversalT
  have hne : ∀ (j : Q15) (b : F2), (fun _ => magicStateT : Q15 → F2 → ℂ) j b ≠ 0 :=
    fun _ => magicStateT_ne_zero
  have hz : ∀ a : Q15 → F2, hammingNorm a < 3 → ∃ c : ℂ,
      QRM15.toStabCode.projector *ᵥ (W (Symp.mk 0 a) *ᵥ resource fun _ => magicStateT) =
        c • (QRM15.toStabCode.projector *ᵥ resource fun _ => magicStateT) := by
    intro a ha
    have hW : W (Symp.mk 0 a : Symp Q15 F2) = toMatrix (Pauli.ofZ a) := by
      rw [W]
      congr 1
    rw [hW, ← hres, projector_mulVec_ofZ_magicState]
    by_cases hd : a ∈ QRM15.C_X.dual
    · have haZ : a ∈ QRM15.C_Z := by
        by_contra hne'
        have := three_le_hammingNorm_logicalZ hd hne'
        omega
      refine ⟨1, ?_⟩
      rw [ite_eq_left hd, one_smul, projector_mulVec_magicState, StabCode.mem_codeSpace.1
        (encoder_mulVec_mem_codeSpace ketPlus) _ (CSSCode.ofZ_mem_toStabCode_iff.2 haZ)]
    · exact ⟨0, by rw [ite_eq_right hd, zero_smul]⟩
  obtain ⟨c, hc⟩ := collapse_of_z hne QRM15.toStabCode hz (q := P.toSymp) hP
  obtain ⟨b, -, hb⟩ := exists_smul_W P
  exact ⟨b * c, by rw [hres, hb, Matrix.smul_mulVec, Matrix.mulVec_smul, hc, smul_smul]⟩

/-- An order on the fifteen qubits, used only to list them. -/
@[reducible]
noncomputable def orderFifteen : LinearOrder Q15 :=
  let L : LinearOrder Q15 :=
    LinearOrder.lift' (Fintype.equivFin Q15) (Fintype.equivFin Q15).injective
  { L.toPartialOrder with
    le_total := L.le_total
    toDecidableLE := L.toDecidableLE
    toDecidableLT := L.toDecidableLT
    toDecidableEq := inferInstance
    compare := fun a b => @compareOfLessAndEq _ a b L.toLT (L.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

/-- **Fifteen `T` gates suffice for fault distance three.** Fifteen states `|T⟩` and `14`
measurements with verified cats and Clifford gates, one for each generator of the `[[15, 1, 3]]`
code: any two faults leave, for every outcome, a state that the ideal decoder rejects or maps to
the output without faults. The number `15` is not claimed to be optimal. -/
theorem fifteen_gates :
    ∃ cs : List (AnyCheck Q15), cs.length = 14 ∧
      (∀ c ∈ cs, ∀ q, ∃ x z s, c.check.U q = letterGate x z s) ∧
      QRM15.toStabCode.projector *ᵥ magicState (Clifford.transversalT Q15) ≠ 0 ∧
      (∀ v w, Rounds cs 0 v w → ∃ z : ℂ, w = z • (QRM15.toStabCode.projector *ᵥ v)) ∧
      ∀ (s₀ s : ℕ) (v w : (Q15 → F2) → ℂ), s₀ + s < 3 →
        (∃ T : Finset Q15, T.card ≤ s₀ ∧ v ∈ reach T (magicState (Clifford.transversalT Q15))) →
          Rounds cs s v w → ∃ z : ℂ, QRM15.toStabCode.projector *ᵥ w =
            z • (QRM15.toStabCode.projector *ᵥ magicState (Clifford.transversalT Q15)) := by
  let _ : LinearOrder Q15 := orderFifteen
  obtain ⟨cs, h1, -, h3, h4, -, h6⟩ := exists_distillation_circuit
    (C := QRM15.toStabCode) (d := 3) fun P hP => fifteen_collapse hP
  refine ⟨cs, ?_, h3, ?_, h4, h6⟩
  · have h7 := QRM15.toStabCode.rank_add_numLogical
    have h8 : Fintype.card Q15 = 15 := by decide
    rw [QRM15.numLogical_eq, h8] at h7
    omega
  · rw [projector_mulVec_magicState]
    refine smul_ne_zero (by norm_num) fun h0 => magicStateT_ne_zero 0 ?_
    have h7 := transversalSdg_mulVec_transversalT_mulVec_plusBar
    rw [h0, Matrix.mulVec_zero] at h7
    rw [← decoder_mulVec_encoder_mulVec magicStateT, ← h7, Matrix.mulVec_zero, Pi.zero_apply]

end Fifteen

end FaultCriterion
