/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Channel.Noise
import FTQCLean.Stabilizer.HashingBound
import FTQCLean.Stabilizer.Hilbert.Decoder

/-!
# Stabilizer codes as capacity codes: the hashing bound for `Q(N)`

The Pauli-frame results on stabilizer codes (`StabCode.hashing_bound`: random stabilizer codes
with maximum-likelihood decoding succeed with probability `→ 1` at rates `< 1 - H₂(p)`) are
statements about the probability that a correction table returns the error up to a stabilizer.
This file turns them into statements about the quantum capacity `Capacity.quantumCapacity`,
defined by encoding and decoding channels of high entanglement fidelity on the Hilbert space
(Gottesman, Chapter 18, the hashing bound; Chapter 19).

**Model.** The qubit Pauli channel `pauliChannel p` applies `1, X, Y, Z` with probabilities
`p 0, p 1, p 2, p 3`. Its Kraus family is rewritten as the mixture `qubitMix p` of the phaseless
Pauli matrices `qubitKraus (x, z)`, and its `n`-th tensor power has the Kraus operators
`√P(v) σ_v` for the Pauli matrices `σ_v` of the classes `v ∈ Symp (Fin n) F2`, with
`P(v) = ∏ p(v_i)` (`qubitMix_tensorPow_op`). A frame `F` of a stabilizer code (an encoder and a
decoder of syndromes) with a **correction table** `Q : syndromes → Symp (Fin n) F2` gives the
capacity code `frameCode F z Q e p`: encode with the encoder of the frame, measure the
syndrome `s`, apply the Pauli correction `σ_{Q s}` and invert the encoder. The decoder is
trace preserving for every table (`StabCode.Frame.sum_conjTranspose_tableKraus_mul_self`).

## Main results

* `fidelity_pauliCode`: the entanglement fidelity of a code with isometric encoder `U` and
  decoder `D_d` on the Pauli channel is `(1 / M²) ∑_v P(v) ∑_d |tr (D_d σ_v U)|²`.
* `StabCode.Frame.tableKraus_mul_toMatrix_mul_encoderMatrix`: after the error `E`, the decoder
  of the table acts as the logical operator `L_{Q s}⁻¹ L_E` on the syndrome of `E`.
* `succProb_le_fidelity_frameCode`: **the core bridge**: the entanglement fidelity of
  `frameCode` is at least the Pauli-frame success probability `succProb` of the table
  (the error and its correction lie in the same coset of the stabilizer), for every table.
* `isAchievableQRate_pauliChannel`: every rate `0 ≤ R < 1 - H₂(p)` is achievable.
* `one_sub_entropy_le_quantumCapacity_pauliChannel`: **the hashing bound**
  `Q(N_p) ≥ 1 - H₂(p)` for every qubit Pauli channel.
* `hashing_le_quantumCapacity_depolarizingChannel`:
  `Q(D_p) ≥ 1 - h₂(p) - p log₂ 3` for the depolarizing channel.

## Restrictions

Qubit Pauli channels only. The bound holds for all correction tables, so it covers the
maximum-likelihood decoders of `StabCode.hashing_bound` and the side-information decoders of
the degenerate codes (`FTQCLean.Quantum.Channel.DSSCapacity`).
-/

open Matrix Finset

namespace Capacity

open Pauli StabCode CosetDecoding

/-! ### Single-qubit Pauli matrices without phase -/

section QubitKraus

/-- The single-qubit Pauli matrix without phase of the class `(x, z)`:
`|s⟩ ↦ (-1)^{z s} |s + x⟩`. It is `1`, `X`, `Z` for `(0, 0)`, `(1, 0)`, `(0, 1)`, and `-i Y`
for `(1, 1)`. -/
noncomputable def qubitKraus (a : F2 × F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s ↦ if t = s + a.1 then (-1) ^ (a.2 * s).val else 0

/-- The label of the single-qubit Pauli class `(x, z)` in the order `I, X, Y, Z` of
`pauliChannel`. -/
def pauliIndex : F2 × F2 ≃ Fin 4 where
  toFun a := ![![0, 3], ![1, 2]] a.1 a.2
  invFun i := ![(0, 0), (1, 0), (1, 1), (0, 1)] i
  left_inv a := by revert a; decide
  right_inv i := by revert i; decide

/-- The distribution of the Pauli class `(x, z)` of one use of `pauliChannel p`. -/
noncomputable def pauliDist (p : Fin 4 → ℝ) (a : F2 × F2) : ℝ :=
  p (pauliIndex a)

theorem pauliDist_nonneg {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (a : F2 × F2) :
    0 ≤ pauliDist p a :=
  hp _

theorem sum_pauliDist (p : Fin 4 → ℝ) : ∑ a, pauliDist p a = ∑ i, p i :=
  Equiv.sum_comp pauliIndex p

/-- The entropy of the Pauli class is the entropy of the distribution `p`. -/
theorem entropy_pauliDist (p : Fin 4 → ℝ) :
    IIDProb.entropy (pauliDist p) = ∑ i, Real.negMulLog (p i) :=
  Equiv.sum_comp pauliIndex (fun i ↦ Real.negMulLog (p i))

/-- The depolarizing channel has the depolarizing distribution of Pauli classes. -/
theorem pauliDist_depolarizing (p : ℝ) :
    pauliDist ![1 - p, p / 3, p / 3, p / 3] = depolarizingDist p := by
  funext a
  obtain ⟨x, z⟩ := a
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp [pauliDist, pauliIndex, depolarizingDist]

theorem zmod_two_val_one : (1 : ZMod 2).val = 1 :=
  rfl

theorem zmod_two_one_add_one' : (1 : ZMod 2) + 1 = 0 :=
  rfl

theorem qubitKraus_apply (a : F2 × F2) (t s : F2) :
    qubitKraus a t s = if t = s + a.1 then (-1) ^ (a.2 * s).val else 0 :=
  rfl

/-- The four single-qubit Pauli matrices of `pauliChannel` are the matrices `qubitKraus` up to
a phase: `Y = i · qubitKraus (1, 1)`. -/
theorem qubitPauli_eq (i : Fin 4) :
    (![1, pauliX, pauliY, pauliZ] : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ) i =
      (![1, 1, Complex.I, 1] : Fin 4 → ℂ) i • qubitKraus (pauliIndex.symm i) := by
  fin_cases i <;> refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [qubitKraus_apply, pauliIndex, pauliX, pauliY, pauliZ, Matrix.mul_apply, F2.sum_univ_two,
      zmod_two_val_one, zmod_two_one_add_one']

/-- The Pauli channel as the mixture of the matrices `qubitKraus a` with the probabilities
`pauliDist p a`. -/
noncomputable def qubitMix (p : Fin 4 → ℝ) : KrausFamily F2 F2 :=
  KrausFamily.mixture (pauliDist p) qubitKraus

/-- **The Pauli channel is the mixture of the phase-free Pauli matrices**: the phase of `Y`
cancels in `Y ρ Yᴴ`. -/
theorem map_qubitMix {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (qubitMix p).map = (pauliChannel p).map := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [qubitMix, pauliChannel, KrausFamily.map_mixture (pauliDist_nonneg hp),
    KrausFamily.map_mixture hp, ← Equiv.sum_comp pauliIndex.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qubitPauli_eq i, pauliDist, Equiv.apply_symm_apply]
  congr 1
  have hc : star ((![1, 1, Complex.I, 1] : Fin 4 → ℂ) i) * (![1, 1, Complex.I, 1] : Fin 4 → ℂ) i
      = 1 := by
    fin_cases i <;> simp
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    hc, one_smul]

end QubitKraus

/-! ### The tensor powers of a Pauli channel -/

section TensorPow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An additive character sends a finite sum to the product of its values. -/
theorem addChar_map_sum {α A : Type*} [AddCommMonoid A] (χ : AddChar A ℂ) (s : Finset α)
    (f : α → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The matrix of the Pauli operator without phase above `v` is the tensor product of the
single-qubit matrices `qubitKraus (v_x i, v_z i)`. -/
theorem toMatrix_ofSymp_eq_piKron (v : Symp ι F2) :
    toMatrix (GenPauli.ofSymp v : Pauli ι) =
      piKronecker fun i ↦ qubitKraus (v (Sum.inl i), v (Sum.inr i)) := by
  ext t s
  rw [toMatrix_apply, piKronecker_apply]
  simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, ZMod.val_zero,
    pow_zero, one_mul, qubitKraus_apply]
  by_cases h : t = s + Symp.x v
  · rw [ite_eq_left h]
    have hi : ∀ i, t i = s i + v (Sum.inl i) := fun i ↦ congrFun h i
    simp only [hi, ite_true]
    simp only [← phaseChar_toPhase]
    rw [dotProduct, map_sum, addChar_map_sum]
    rfl
  · rw [ite_eq_right h]
    have hex : ∃ i, t i ≠ s i + v (Sum.inl i) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

omit [Fintype ι] [DecidableEq ι] in
theorem sympEquivPi_symm_pair (j : ι → F2 × F2) :
    (fun i ↦ (sympEquivPi.symm j (Sum.inl i), sympEquivPi.symm j (Sum.inr i))) = j :=
  rfl

/-- The Kraus operators of `n` uses of the Pauli channel: `√(P(v)) · σ_v` for the Pauli
operators `σ_v` without phase. -/
theorem qubitMix_tensorPow_op (p : Fin 4 → ℝ) (n : ℕ) (j : Fin n → F2 × F2) :
    ((qubitMix p).tensorPow n).op j =
      (((∏ i, √(pauliDist p (j i)) : ℝ)) : ℂ) •
        toMatrix (GenPauli.ofSymp (sympEquivPi.symm j) : Pauli (Fin n)) := by
  change piKronecker (fun i ↦ ((√(pauliDist p (j i)) : ℝ) : ℂ) • qubitKraus (j i)) = _
  rw [toMatrix_ofSymp_eq_piKron]
  ext t s
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Complex.ofReal_prod]
  rfl

end TensorPow

/-! ### Codes for the Pauli channel and their entanglement fidelity -/

section PauliCode

variable {n M : ℕ}

/-- The code for `n` uses of the Pauli channel with the isometric encoder `U` and the decoding
channel `D`. -/
def pauliCode (p : Fin 4 → ℝ) (U : Matrix (Fin n → F2) (Fin M) ℂ) (hU : Uᴴ * U = 1)
    (D : KrausFamily (Fin n → F2) (Fin M)) (hD : D.IsTP) : CapacityCode (pauliChannel p) n M :=
  ⟨KrausFamily.single U, D, by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hU], hD⟩

/-- **The entanglement fidelity of a code for the Pauli channel**: with the encoder `U` and the
decoder of Kraus operators `D_d`,
`F_e = (1 / M²) ∑_v P(v) ∑_d |tr (D_d σ_v U)|²`, a sum over the Pauli errors `σ_v` of the `n`
qubits, weighted by their probability `P(v) = ∏ p(v_i)`. -/
theorem fidelity_pauliCode {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (U : Matrix (Fin n → F2) (Fin M) ℂ) (hU : Uᴴ * U = 1)
    (D : KrausFamily (Fin n → F2) (Fin M)) (hD : D.IsTP) :
    (pauliCode p U hU D hD).fidelity =
      (∑ v : Symp (Fin n) F2, iidPauli (pauliDist p) v *
        ∑ d, Complex.normSq (D.op d * toMatrix (GenPauli.ofSymp v : Pauli (Fin n)) * U).trace) /
        (M : ℝ) ^ 2 := by
  have h1 : ((pauliChannel p).tensorPow n).map = ((qubitMix p).tensorPow n).map :=
    (KrausFamily.map_tensorPow_congr (map_qubitMix hp) n).symm
  have h2 : (pauliCode p U hU D hD).channel =
      ((D.comp ((qubitMix p).tensorPow n)).comp (KrausFamily.single U)).map := by
    refine LinearMap.ext fun ρ ↦ ?_
    simp only [CapacityCode.channel, pauliCode, LinearMap.comp_apply, h1, KrausFamily.map_comp]
  rw [CapacityCode.fidelity, h2, entFidelity_map, Fintype.card_fin]
  congr 1
  change ∑ x : (D.Index × (Fin n → F2 × F2)) × Unit,
    Complex.normSq ((D.op x.1.1 * ((qubitMix p).tensorPow n).op x.1.2) * U).trace = _
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_comm, ← Equiv.sum_comp sympEquivPi.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [qubitMix_tensorPow_op, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.prod_mul_distrib, iidPauli_eq,
    Equiv.apply_symm_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (pauliDist_nonneg hp _)

end PauliCode

end Capacity

/-! ### The decoder of a stabilizer code with an arbitrary correction table -/

namespace StabCode.Frame

open Pauli

section Table

variable {ι lam κ : Type} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (F : S.Frame lam κ) (Q : (κ → F2) → Symp ι F2)

/-- The logical action of the identity on the code is trivial. -/
theorem logicalAction_one_zero : F.logicalAction 1 0 = 1 := by
  have h := F.logicalAction_dec 0
  rwa [F.dec_zero] at h

/-- **The table decodes correctly**: if the error `E` and the correction `Q (syndrome E)` lie in
the same coset of the stabilizer, the corrected logical action is a phase. -/
theorem toSymp_logicalAction_table_eq_zero {E : Pauli ι}
    (h : E.toSymp - Q (F.syndrome E) ∈ S.hat) :
    ((F.logicalAction (GenPauli.ofSymp (Q (F.syndrome E))) 0)⁻¹ *
      F.logicalAction E 0).toSymp = 0 := by
  set C : Pauli ι := GenPauli.ofSymp (Q (F.syndrome E)) with hC
  have hCsym : C.toSymp = Q (F.syndrome E) := GenPauli.toSymp_ofSymp _
  -- the correction has the syndrome of the error
  have hsyn : F.syndrome C = F.syndrome E := by
    have hmem : C.toSymp - E.toSymp ∈ Symp.dual S.hat := by
      have : C.toSymp - E.toSymp = -(E.toSymp - Q (F.syndrome E)) := by rw [hCsym]; abel
      rw [this]
      exact S.hat_le_dual (S.hat.neg_mem h)
    have := (F.isBasis.isGeneratedBy.sympSyndrome_eq_iff C.toSymp E.toSymp).2 hmem
    rwa [sympSyndrome_toSymp, sympSyndrome_toSymp] at this
  -- the logical action of `C⁻¹` on the coset of `C` is the inverse of that of `C`
  have hinv : F.logicalAction C⁻¹ (F.syndrome C) = (F.logicalAction C 0)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h1 := F.logicalAction_mul C⁻¹ C 0
    rw [inv_mul_cancel, F.logicalAction_one_zero, zero_add] at h1
    exact h1.symm
  have hmul := F.logicalAction_mul C⁻¹ E 0
  rw [zero_add, ← hsyn, hinv] at hmul
  rw [← hmul, F.logicalAction_toSymp_eq_zero_iff]
  have hs0 : F.syndrome (C⁻¹ * E) = 0 := by
    simp only [Frame.syndrome, syndrome_mul, syndrome_inv]
    rw [show Pauli.syndrome F.gen C = F.syndrome C from rfl, hsyn]
    funext i
    exact CharTwo.add_self_eq_zero _
  rw [hs0, F.dec_zero, GenPauli.toSymp_one, sub_zero, GenPauli.toSymp_mul, GenPauli.toSymp_inv,
    hCsym]
  have : -Q (F.syndrome E) + E.toSymp = E.toSymp - Q (F.syndrome E) := by abel
  rwa [this]

end Table

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState) (Q : (κ → F2) → Symp ι F2)

/-- The Kraus operators of the decoder with the correction table `Q`: on the syndrome `s`, the
ideal decoder of the frame (undo `dec s` and the encoder), followed by the logical Pauli
correction that turns `dec s` into the operator `σ_{Q s}` of the table. Up to a phase this is
the measurement of the syndrome, the correction `σ_{Q s}` and the inverse of the encoder. -/
noncomputable def tableKraus (s : κ → F2) : Matrix (lam → F2) (ι → F2) ℂ :=
  (toMatrix (F.logicalAction (GenPauli.ofSymp (Q s)) 0))ᴴ * F.decodeKraus z s

/-- The decoder with an arbitrary correction table is trace preserving. -/
theorem sum_conjTranspose_tableKraus_mul_self [DecidableEq κ] :
    ∑ s, (F.tableKraus z Q s)ᴴ * F.tableKraus z Q s = 1 := by
  have hu : ∀ P : Pauli lam, toMatrix P * (toMatrix P)ᴴ = 1 := fun P ↦
    Matrix.mem_unitaryGroup_iff.1 (toMatrix_mem_unitaryGroup P)
  rw [← F.sum_conjTranspose_decodeKraus_mul_self z]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tableKraus, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (F.decodeKraus z s), hu, Matrix.one_mul]

/-- **The decoder after a Pauli error**: on the syndrome of the error it performs the logical
operator `(L_{Q s})⁻¹ L_E`, the logical action of the error corrected by the table, and it
returns zero on every other syndrome. -/
theorem tableKraus_mul_toMatrix_mul_encoderMatrix (E : Pauli ι) (s : κ → F2) :
    F.tableKraus z Q s * toMatrix E * F.encoderMatrix z =
      if s = F.syndrome E then
        toMatrix ((F.logicalAction (GenPauli.ofSymp (Q s)) 0)⁻¹ * F.logicalAction E 0)
      else 0 := by
  rw [tableKraus, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (F.decodeKraus z s),
    F.decodeKraus_mul_toMatrix_mul_encoderMatrix z E s]
  split_ifs
  · rw [conjTranspose_toMatrix, map_mul]
  · rw [Matrix.mul_zero]

end StabCode.Frame

namespace Capacity

open Pauli StabCode CosetDecoding

/-! ### The capacity code of a stabilizer code -/

section FrameCode

theorem trace_submatrix_equiv {m k : Type} [Fintype m] [Fintype k] (A : Matrix k k ℂ)
    (e : m ≃ k) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ A i i

/-- A Pauli matrix with no Pauli part, a phase `i^a` on `m` qubits, has `|tr|² = 4^m`. -/
theorem normSq_trace_toMatrix_of_toSymp_eq_zero {lam : Type} [Fintype lam] [DecidableEq lam]
    {P : Pauli lam} (h : P.toSymp = 0) :
    Complex.normSq (toMatrix P).trace = 4 ^ Fintype.card lam := by
  rw [trace_toMatrix, ite_eq_left h, Complex.normSq_mul, map_pow, map_pow, Complex.normSq_I,
    one_pow, mul_one]
  norm_num [Complex.normSq_ofNat, pow_mul]

theorem isometry_encoderMatrix_submatrix {n M : ℕ} {lam : Type} [Fintype lam] [DecidableEq lam]
    {S : StabCode (Fin n)} (L : S.LogicalFrame lam) (z : L.ZeroState) (e : Fin M ≃ (lam → F2)) :
    ((L.encoderMatrix z).submatrix id e)ᴴ * (L.encoderMatrix z).submatrix id e = 1 := by
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    L.conjTranspose_encoderMatrix_mul_self, Matrix.submatrix_one_equiv]

variable {n M : ℕ} {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  {S : StabCode (Fin n)} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
  (Q : (κ → F2) → Symp (Fin n) F2) (e : Fin M ≃ (lam → F2))

/-- The decoder of the frame `F` with the correction table `Q`, on the `M`-dimensional system
`Fin M ≃ (lam → F2)`. -/
noncomputable def tableDecoder : KrausFamily (Fin n → F2) (Fin M) :=
  ⟨κ → F2, fun s ↦ (F.tableKraus z Q s).submatrix e id⟩

theorem isTP_tableDecoder : (tableDecoder F z Q e).IsTP := by
  change ∑ s : κ → F2, ((F.tableKraus z Q s).submatrix e id)ᴴ *
    (F.tableKraus z Q s).submatrix e id = 1
  simp only [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [← Matrix.submatrix_sum, F.sum_conjTranspose_tableKraus_mul_self z Q,
    Matrix.submatrix_id_id]

/-- **The capacity code of a stabilizer code with a correction table**: encode with the
encoder of the frame `F`, decode with the syndrome measurement and the correction table `Q`. -/
noncomputable def frameCode (p : Fin 4 → ℝ) : CapacityCode (pauliChannel p) n M :=
  pauliCode p ((F.encoderMatrix z).submatrix id e)
    (isometry_encoderMatrix_submatrix F.toLogicalFrame z e) (tableDecoder F z Q e)
    (isTP_tableDecoder F z Q e)

/-- **A stabilizer code with a correction table is a capacity code at least as good as its
decoding**: the entanglement fidelity of `frameCode` on the Pauli channel is at least the
probability `P_OK` that the error and the correction of its syndrome lie in the same coset of
the stabilizer (Gottesman, Proposition 3.13), for any table `Q`. -/
theorem succProb_le_fidelity_frameCode {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) :
    succProb S.hat.toAddSubgroup (sympSyndrome F.gen) (iidPauli (pauliDist p)) Q ≤
      (frameCode F z Q e p).fidelity := by
  have hM : (M : ℝ) = 2 ^ Fintype.card lam := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card] at this
    exact_mod_cast this
  have hM2 : (M : ℝ) ^ 2 = 4 ^ Fintype.card lam := by
    rw [hM, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by rw [hM2]; positivity
  rw [frameCode, fidelity_pauliCode hp, le_div_iff₀ hMpos, succProb, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hw := iidPauli_nonneg (pauliDist_nonneg hp) v
  have hterm : ∀ s : (tableDecoder F z Q e).Index,
      (tableDecoder F z Q e).op s * toMatrix (GenPauli.ofSymp v) *
      (F.encoderMatrix z).submatrix id e =
      (F.tableKraus z Q s * toMatrix (GenPauli.ofSymp v) * F.encoderMatrix z).submatrix e e := by
    intro s
    ext i j
    simp [tableDecoder, Matrix.mul_apply, Matrix.submatrix_apply]
  simp only [hterm, trace_submatrix_equiv]
  split_ifs with hs
  · rw [hM2]
    refine mul_le_mul_of_nonneg_left ?_ hw
    set E : Pauli (Fin n) := GenPauli.ofSymp v
    have hE : E.toSymp - Q (F.syndrome E) ∈ S.hat := by
      rw [GenPauli.toSymp_ofSymp]
      exact hs
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun s _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ (F.syndrome E)))
    rw [F.tableKraus_mul_toMatrix_mul_encoderMatrix z Q E, ite_eq_left rfl,
      normSq_trace_toMatrix_of_toSymp_eq_zero (F.toSymp_logicalAction_table_eq_zero Q hE)]
  · rw [zero_mul]
    exact mul_nonneg hw (Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _)

end FrameCode

/-! ### The hashing bound for the quantum capacity -/

section Hashing

/-- **The hashing bound is achievable in the Hilbert-space model**: on the qubit Pauli channel
with error probabilities `p = (p_I, p_X, p_Y, p_Z)`, every rate `R ≥ 0` with
`R < 1 - H₂(p)` (entropy in natural units: `R log 2 + H(p) < log 2`) is achievable, by random
stabilizer codes with their maximum-likelihood decoders turned into capacity codes
(`succProb_le_fidelity_frameCode`). -/
theorem isAchievableQRate_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + ∑ i, Real.negMulLog (p i) < Real.log 2) :
    IsAchievableQRate (pauliChannel p) R := by
  intro ε hε
  obtain ⟨N, hN⟩ := hashing_bound (pauliDist_nonneg hp) (by rw [sum_pauliDist, hp1]) hR0
    (by rwa [entropy_pauliDist]) hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  obtain ⟨S, hSk, hS⟩ := hN n (le_of_max_le_left hn)
  obtain ⟨gen, hgen⟩ := S.exists_isBasis
  obtain ⟨L⟩ := S.exists_logicalFrame
  obtain ⟨F, -, -, -⟩ := exists_frame hgen L
  obtain ⟨z⟩ := F.toLogicalFrame.nonempty_zeroState
  obtain ⟨Q, hQ⟩ := exists_isMaxLikelihood S.hat.toAddSubgroup (sympSyndrome F.gen)
    (iidPauli (pauliDist p))
  have hsucc := hS (sympSyndrome F.gen) F.isBasis.isGeneratedBy.sympSyndrome_eq_iff Q hQ
  let e : Fin (2 ^ S.numLogical) ≃ (Fin S.numLogical → F2) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨2 ^ S.numLogical, ?_, frameCode F z Q e p,
    hsucc.trans (succProb_le_fidelity_frameCode F z Q e hp)⟩
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast this
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    le_div_iff₀ hn0]
  nlinarith

/-- **The hashing bound on the quantum capacity of a Pauli channel**:
`Q(N_p) ≥ 1 - H₂(p)`, with `H₂(p)` the Shannon entropy of the error distribution in bits. With
`Q(N) = sup {achievable rates}` defined by encoding and decoding channels of high entanglement
fidelity (`Capacity.quantumCapacity`), this is the Hilbert-space form of
`StabCode.one_sub_entropy_div_le_stabilizerCapacity`. -/
theorem one_sub_entropy_le_quantumCapacity_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    1 - (∑ i, Real.negMulLog (p i)) / Real.log 2 ≤ quantumCapacity (pauliChannel p) := by
  have hN := isTP_pauliChannel hp hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
  rcases lt_or_ge R 0 with hR0 | hR0
  · exact hR0.le.trans (quantumCapacity_nonneg hN)
  · refine le_csSup (bddAbove_achievable hN) (isAchievableQRate_pauliChannel hp hp1 hR0 ?_)
    have h1 : R * Real.log 2 < (1 - (∑ i, Real.negMulLog (p i)) / Real.log 2) * Real.log 2 :=
      mul_lt_mul_of_pos_right hR hlog2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hlog2.ne'] at h1
    linarith

/-- The Shannon entropy of the depolarizing distribution is `h(p) + p log 3`. -/
theorem sum_negMulLog_depolarizing' (p : ℝ) :
    ∑ i, Real.negMulLog ((![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i) =
      Real.binEntropy p + p * Real.log 3 := by
  rw [← entropy_pauliDist, pauliDist_depolarizing, entropy_depolarizingDist]

/-- **The hashing bound on the quantum capacity of the depolarizing channel**:
`Q(D_p) ≥ 1 - h₂(p) - p log₂ 3` (Bennett–DiVincenzo–Smolin–Wootters 1996). -/
theorem hashing_le_quantumCapacity_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (Real.binEntropy p + p * Real.log 3) / Real.log 2 ≤
      quantumCapacity (depolarizingChannel p) := by
  have hw : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hs : ∑ i, (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i = 1 := by
    simp only [Fin.sum_univ_four]
    simp
    ring
  have h := one_sub_entropy_le_quantumCapacity_pauliChannel hw hs
  rwa [sum_negMulLog_depolarizing'] at h

end Hashing

end Capacity
