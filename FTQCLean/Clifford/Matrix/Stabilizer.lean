/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# Clifford operations and Pauli measurements on stabilizer codes

The stabilizer formalism against the matrix semantics. The code space of a set of Pauli
operators is `Pauli.fixedSpace` and that of a stabilizer is `StabCode.codeSpace`, both from
`FTQCLean.Stabilizer.Hilbert.CodeSpace`. A Clifford unitary maps the code space of
a stabilizer onto the code space of the image stabilizer (Procedure 6.3). The measurement of a
Hermitian Pauli operator that does not commute with the stabilizer has two outcomes of
probability `1/2`, and each outcome maps the code space onto the code space of the stabilizer
given by the rule of Theorem 6.6, with the logical operators transformed by the same rule.
Putting the steps together gives the Gottesman-Knill theorem: the stabilizer simulation
`StabCircuit.sim` of an adaptive circuit computes the probability of every sequence of
measurement outcomes and a stabilizer of the final state.

The Gottesman-Knill theorem is stated as the correctness of the simulation. The simulation
manipulates only Pauli operators: `n` generators, each a string of `2n + 2` bits, updated by
the rules `StabFrame.map` and `StabFrame.measure`. The running time `O(n^2 m)` of the book is
proved for the simulator of `FTQCLean.Clifford.TableauSim`.

Source: Gottesman, Sections 6.2.2 and 6.2.3.

## Main definitions

* `Pauli.measProj P b`: the projection `(1 + (-1)^b P) / 2` of the measurement of `P`.
* `StabCircuit.branchOp C bs`: the operator applied by the adaptive circuit `C` to the state
  when the measurement outcomes are `bs`.

## Main statements

* `Pauli.map_fixedSpace_of_forall_mul_eq`, `Clifford.map_fixedSpace`, `Clifford.map_codeSpace`:
  Procedure 6.3.
* `Pauli.map_measProj_fixedSpace`, `Pauli.star_measProj_mulVec`,
  `StabFrame.IsValid.measProj_mul_logX_mulVec`: Theorem 6.6.
* `StabCircuit.sim_spec`: Theorem 6.7 (Gottesman-Knill).
-/

open Matrix

/-- The operator exchanging two registers of the same kind: `|a, b⟩ ↦ |b, a⟩`. For two blocks of
a code it is the transversal SWAP, which swaps every qubit of the first block with the
corresponding qubit of the second block. -/
def Matrix.swapOp (m : Type*) [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun a b => if a = b.swap then 1 else 0

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(-1)^b P` as a matrix. -/
theorem toMatrix_signed (b : F2) (P : Pauli ι) :
    Pauli.toMatrix (Pauli.signed b P) = (-1 : ℂ) ^ b.val • Pauli.toMatrix P := by
  rw [Pauli.signed_eq_scalar_mul, map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, Pauli.phaseChar_toPhase]

/-! ### Clifford operations on code spaces -/

/-- A unitary that conjugates the matrix of every Pauli operator `P` to the matrix of `φ P`
maps the code space of a set `S` of Pauli operators onto the code space of the image `φ '' S`
(Gottesman, Procedure 6.3, p. 95: the output state lies in the stabilizer code with generators
`U(N_j)`). -/
theorem map_fixedSpace_of_forall_mul_eq {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) (φ : PauliAut ι)
    (h : ∀ P : Pauli ι, U * toMatrix P = toMatrix (φ P) * U) (S : Set (Pauli ι)) :
    (fixedSpace S).map U.mulVecLin = fixedSpace (φ '' S) := by
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  ext χ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ _ ⟨P, hP, rfl⟩
    exact (Matrix.mulVec_eq_self_iff_of_mul_eq hU (h P) ψ).mp (hψ P hP)
  · intro hχ
    have hχ' : U *ᵥ (Uᴴ *ᵥ χ) = χ := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    refine ⟨Uᴴ *ᵥ χ, fun P hP => (Matrix.mulVec_eq_self_iff_of_mul_eq hU (h P) _).mpr ?_, hχ'⟩
    rw [hχ']
    exact hχ _ ⟨P, hP, rfl⟩

end Pauli

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Clifford unitary maps the code space of a set `S` of Pauli operators onto the code space
of its image under conjugation (Gottesman, Procedure 6.3, p. 95). -/
theorem map_fixedSpace (U : Clifford ι) (S : Set (Pauli ι)) :
    (fixedSpace S).map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      fixedSpace (conjAut U '' S) :=
  Pauli.map_fixedSpace_of_forall_mul_eq (U : Matrix.unitaryGroup (ι → F2) ℂ).property (conjAut U)
    (fun P => by rw [toMatrix_conjAut, Matrix.mul_assoc, conjTranspose_mul_self, Matrix.mul_one]) S

/-- A Clifford unitary maps the code space of a stabilizer onto the code space of the image
stabilizer (Gottesman, Procedure 6.3, p. 95). -/
theorem map_codeSpace (U : Clifford ι) (S : StabCode ι) :
    S.codeSpace.map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      (S.mapAut (conjAut U)).codeSpace :=
  map_fixedSpace U (S : Set (Pauli ι))

end Clifford

/-- Two words are equal exactly when they agree away from the letter `j` and at `j`. -/
theorem Function.eq_iff_forall_ne_and {α β : Type*} (j : α) (t s : α → β) :
    t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
  refine ⟨fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩, fun ⟨h, hj⟩ => funext fun i => ?_⟩
  by_cases hi : i = j
  · exact hi ▸ hj
  · exact h i hi

/-! ### Measurement of a Pauli operator -/

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projection onto the eigenspace of the Hermitian Pauli operator `P` with eigenvalue
`(-1)^b`: the operator applied to the state when the measurement of `P` has outcome `(-1)^b`
(Gottesman, eq. (6.61), p. 96). -/
noncomputable def measProj (P : Pauli ι) (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + toMatrix (signed b P))

/-- The two measurement projections of a Pauli operator sum to the identity. -/
theorem sum_measProj (P : Pauli ι) : ∑ b : F2, measProj P b = 1 := by
  rw [F2.sum_eq, measProj, measProj, signed_zero, signed_one, toMatrix_neg, ← smul_add]
  rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) + toMatrix P + (1 + -toMatrix P) =
    (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The projection of a measurement is Hermitian. -/
theorem measProj_isHermitian {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    (measProj P b).IsHermitian := by
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [measProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, hhalf, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, (isHermitian_toMatrix_iff.2 (isHermitian_signed hP)).eq]

theorem toMatrix_signed_mul_measProj {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    toMatrix (signed b P) * measProj P b = measProj P b := by
  rw [measProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    toMatrix_mul_self_of_isHermitian (isHermitian_signed hP), add_comm]

/-- The spectral projections of two commuting Pauli checks commute for
every pair of outcomes. -/
theorem commute_measProj {P Q : Pauli ι} (h : Commute P Q) (a b : F2) :
    Commute (measProj P a) (measProj Q b) := by
  have hc : Commute (signed a P) (signed b Q) :=
    (GenPauli.commute_congr (toSymp_signed a P) (toSymp_signed b Q)).2 h
  have hm : Commute (1 + toMatrix (signed a P)) (1 + toMatrix (signed b Q)) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right
      (GenPauli.toMatrix_commute phaseChar hc))
  change measProj P a * measProj Q b = measProj Q b * measProj P a
  simp only [measProj, Matrix.mul_smul, Matrix.smul_mul, hm.eq]

/-- Right-multiplying `measProj P b` by `P` pulls out the eigenvalue `(-1)^b`. -/
theorem measProj_mul_toMatrix_self {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    measProj P b * toMatrix P = (-1 : ℂ) ^ b.val • measProj P b := by
  have hsign : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hP' : toMatrix P = (-1 : ℂ) ^ b.val • toMatrix (signed b P) := by
    rw [toMatrix_signed, smul_smul, hsign, one_smul]
  have h : measProj P b * toMatrix (signed b P) = measProj P b := by
    rw [measProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      toMatrix_mul_self_of_isHermitian (isHermitian_signed hP), add_comm]
  conv_lhs => rw [hP']
  rw [Matrix.mul_smul, h]

/-- The two projections of the measurement of `P` add up to the identity. -/
theorem measProj_zero_add_measProj_one (P : Pauli ι) : measProj P 0 + measProj P 1 = 1 := by
  rw [measProj, measProj, toMatrix_signed, toMatrix_signed, ZMod.val_zero, pow_zero, one_smul,
    show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul, ← smul_add, add_add_add_comm,
    add_neg_cancel, add_zero, ← two_smul ℂ, smul_smul]
  norm_num

/-- The projection of a measurement is idempotent. -/
theorem measProj_mul_self {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    measProj P b * measProj P b = measProj P b := by
  calc measProj P b * measProj P b
      = (1 / 2 : ℂ) • (1 + toMatrix (signed b P)) * measProj P b := rfl
    _ = (1 / 2 : ℂ) • (measProj P b + toMatrix (signed b P) * measProj P b) := by
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • measProj P b) := by
        rw [toMatrix_signed_mul_measProj hP b, two_smul]
    _ = measProj P b := by
        rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private theorem commute_toMatrix_measProj {N P : Pauli ι} (h : Commute N P) (b : F2) :
    Commute (toMatrix N) (measProj P b) := by
  have hM : Commute (toMatrix N) (toMatrix (signed b P)) :=
    GenPauli.toMatrix_commute phaseChar
      ((GenPauli.commute_congr rfl (toSymp_signed b P).symm).1 h)
  simp only [measProj, Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hM.eq]

private theorem measProj_mul_toMatrix_of_not_commute {M P : Pauli ι} (h : ¬ Commute M P)
    (b : F2) : measProj P b * toMatrix M = toMatrix M * measProj P (b + 1) := by
  have hPM : ¬ Commute (signed b P) M := fun hc =>
    h ((GenPauli.commute_congr rfl (toSymp_signed b P)).1 hc.symm)
  have hanti : signed b P * M = M * signed (b + 1) P := by
    rw [signed_add_one, mul_neg]
    exact (commute_or_mul_eq_neg_mul _ _).resolve_left hPM
  have hmat : toMatrix (signed b P) * toMatrix M = toMatrix M * toMatrix (signed (b + 1) P) := by
    rw [← map_mul, hanti, map_mul]
  simp only [measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hmat]

/-- If `(-1)^b P` is in the stabilizer of the state, the measurement of `P` gives the outcome
`(-1)^b` with certainty and does not change the state (Gottesman, Procedure 6.4, p. 99,
step (c)). -/
theorem measProj_mulVec_of_mem {S : Set (Pauli ι)} {P : Pauli ι} {b : F2}
    (h : signed b P ∈ S) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P b *ᵥ ψ = ψ := by
  rw [measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hψ _ h, ← two_smul ℂ ψ,
    smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- If `-(-1)^b P` is in the stabilizer of the state, the outcome `(-1)^b` does not occur
(Gottesman, Procedure 6.4, p. 99, step (c)). -/
theorem measProj_mulVec_of_neg_mem {S : Set (Pauli ι)} {P : Pauli ι} {b : F2}
    (h : signed (b + 1) P ∈ S) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P b *ᵥ ψ = 0 := by
  have hneg : signed b P = -signed (b + 1) P := by
    rw [signed_add_one, neg_neg]
  rw [measProj, hneg, toMatrix_neg, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, hψ _ h, add_neg_cancel, smul_zero]

/-- The expectation of a Pauli operator vanishes in a state fixed by a Pauli operator that
anticommutes with it. -/
theorem star_dotProduct_toMatrix_mulVec_eq_zero {P M : Pauli ι} (h : ¬ Commute P M)
    {ψ : (ι → F2) → ℂ} (hψ : toMatrix M *ᵥ ψ = ψ) : star ψ ⬝ᵥ (toMatrix P *ᵥ ψ) = 0 := by
  have hanti : P * M = -(M * P) := (commute_or_mul_eq_neg_mul _ _).resolve_left h
  refine CharZero.eq_neg_self_iff.1 ?_
  calc star ψ ⬝ᵥ (toMatrix P *ᵥ ψ)
      = star (toMatrix M *ᵥ ψ) ⬝ᵥ ((toMatrix P * toMatrix M) *ᵥ ψ) := by
        rw [← Matrix.mulVec_mulVec, hψ]
    _ = -(star (toMatrix M *ᵥ ψ) ⬝ᵥ (toMatrix M *ᵥ (toMatrix P *ᵥ ψ))) := by
        rw [← map_mul, hanti, toMatrix_neg, map_mul, Matrix.neg_mulVec, dotProduct_neg,
          ← Matrix.mulVec_mulVec]
    _ = -(star ψ ⬝ᵥ (toMatrix P *ᵥ ψ)) := by
        rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry
          (Unitary.star_mul_self_of_mem (toMatrix_mem_unitaryGroup M))]

/-- When some element of the stabilizer of the state does not commute with the measured
Hermitian Pauli operator `P`, each of the two outcomes has probability `1/2` (Gottesman,
Section 6.2.3, p. 96). -/
theorem star_measProj_mulVec {S : Set (Pauli ι)} {P : Pauli ι} (hP : P.IsHermitian)
    (h : ∃ M ∈ S, ¬ Commute M P) (b : F2) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    star (measProj P b *ᵥ ψ) ⬝ᵥ (measProj P b *ᵥ ψ) = (1 / 2 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  obtain ⟨M, hM, hMP⟩ := h
  have hPM : ¬ Commute (signed b P) M := fun hc =>
    hMP ((GenPauli.commute_congr rfl (toSymp_signed b P)).1 hc.symm)
  have hzero := star_dotProduct_toMatrix_mulVec_eq_zero hPM (hψ M hM)
  rw [Matrix.star_mulVec_dotProduct_mulVec, (measProj_isHermitian hP b).eq,
    measProj_mul_self hP b, measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul, hzero, add_zero]

/-- After the measurement of a Hermitian Pauli operator `P` with outcome `(-1)^b` on a state
stabilized by `S`, the state is stabilized by `(-1)^b P` and by the elements of `S` commuting
with `P` (Gottesman, Section 6.2.3, p. 97). -/
theorem measProj_mulVec_mem {S : Subgroup (Pauli ι)} {P : Pauli ι} (hP : P.IsHermitian)
    (b : F2) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    measProj P b *ᵥ ψ ∈ fixedSpace (measureSubgroup S P b : Set (Pauli ι)) := by
  rw [measureSubgroup, fixedSpace_closure, mem_fixedSpace]
  rintro Q (rfl | ⟨hQ, hQP⟩)
  · rw [Matrix.mulVec_mulVec, toMatrix_signed_mul_measProj hP b]
  · rw [Matrix.mulVec_mulVec, (commute_toMatrix_measProj hQP b).eq, ← Matrix.mulVec_mulVec,
      hψ Q hQ]

/-- For a stabilizer `S`, a Hermitian Pauli operator `P` and an element of `S` not commuting
with `P`: the projection of the outcome `(-1)^b` maps the code space of `S` onto the code space
of the stabilizer `Pauli.measureSubgroup S P b`. With `Pauli.star_measProj_mulVec`, which says
that `√2` times the projection preserves inner products on the code space, this is the
statement that no information about the encoded state is lost or gained (Gottesman, Theorem
6.6, pp. 97-98, step 4, and the discussion after Corollary 6.5). -/
theorem map_measProj_fixedSpace {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S)
    {P : Pauli ι} (hP : P.IsHermitian) (h : ∃ M ∈ S, ¬ Commute M P) (b : F2) :
    (fixedSpace (S : Set (Pauli ι))).map (measProj P b).mulVecLin =
      fixedSpace (measureSubgroup S P b : Set (Pauli ι)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact measProj_mulVec_mem hP b hψ
  · intro χ hχ
    obtain ⟨M, hM, hMP⟩ := h
    have hMsq : M * M = 1 :=
      (mul_self_eq_one_or M).resolve_right fun hneg => hS (hneg ▸ S.mul_mem hM hM)
    have hComm : ∀ A ∈ S, ∀ B ∈ S, Commute A B := fun A hA B hB =>
      (commute_or_mul_eq_neg_mul A B).resolve_right fun hAB => hS <| by
        have hmem : A * B * (B * A)⁻¹ ∈ S :=
          S.mul_mem (S.mul_mem hA hB) (S.inv_mem (S.mul_mem hB hA))
        rwa [hAB, neg_mul, mul_inv_cancel] at hmem
    have hMP1 : Symp.form M.toSymp P.toSymp = 1 :=
      F2.eq_one_of_ne_zero fun h0 => hMP (commute_iff.2 h0)
    let ψ : (ι → F2) → ℂ := χ + toMatrix M *ᵥ χ
    have hMψ : toMatrix M *ᵥ ψ = ψ := by
      simp only [ψ, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← map_mul, hMsq, map_one,
        Matrix.one_mulVec, add_comm]
    have hNψ : ∀ N ∈ S, Commute N P → toMatrix N *ᵥ ψ = ψ := by
      intro N hN hNP
      have hNχ : toMatrix N *ᵥ χ = χ :=
        hχ N (Subgroup.subset_closure (Or.inr ⟨hN, hNP⟩))
      have hNM : toMatrix N * toMatrix M = toMatrix M * toMatrix N :=
        (GenPauli.toMatrix_commute phaseChar (hComm N hN M hM)).eq
      simp only [ψ, Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, hNχ]
      rw [← Matrix.mulVec_mulVec, hNχ]
    refine ⟨ψ, fun Q hQ => ?_, ?_⟩
    · by_cases hQP : Commute Q P
      · exact hNψ Q hQ hQP
      · have hQP1 : Symp.form Q.toSymp P.toSymp = 1 :=
          F2.eq_one_of_ne_zero fun h0 => hQP (commute_iff.2 h0)
        have hMQP : Commute (M * Q) P := by
          rw [commute_iff, GenPauli.toSymp_mul, map_add, LinearMap.add_apply, hMP1, hQP1,
            F2.add_self]
        have hMQ_eq : M * (M * Q) = Q := by
          rw [← mul_assoc, hMsq, one_mul]
        calc toMatrix Q *ᵥ ψ
            = toMatrix (M * (M * Q)) *ᵥ ψ := by rw [hMQ_eq]
          _ = toMatrix M *ᵥ (toMatrix (M * Q) *ᵥ ψ) := by
              rw [map_mul, ← Matrix.mulVec_mulVec]
          _ = toMatrix M *ᵥ ψ := by rw [hNψ (M * Q) (S.mul_mem hM hQ) hMQP]
          _ = ψ := hMψ
    · have hPχ : signed b P ∈ measureSubgroup S P b := Subgroup.subset_closure (Or.inl rfl)
      have h1 : measProj P b *ᵥ χ = χ := measProj_mulVec_of_mem hPχ hχ
      have h2 : measProj P (b + 1) *ᵥ χ = 0 := by
        have hmem : signed (b + 1 + 1) P ∈ measureSubgroup S P b := by
          rwa [add_assoc, F2.add_self, add_zero]
        exact measProj_mulVec_of_neg_mem hmem hχ
      change measProj P b *ᵥ ψ = χ
      calc measProj P b *ᵥ ψ
          = measProj P b *ᵥ χ + measProj P b *ᵥ (toMatrix M *ᵥ χ) := Matrix.mulVec_add _ _ _
        _ = χ + (measProj P b * toMatrix M) *ᵥ χ := by rw [h1, Matrix.mulVec_mulVec]
        _ = χ + (toMatrix M * measProj P (b + 1)) *ᵥ χ := by
            rw [measProj_mul_toMatrix_of_not_commute hMP b]
        _ = χ + toMatrix M *ᵥ (measProj P (b + 1) *ᵥ χ) := by rw [← Matrix.mulVec_mulVec]
        _ = χ := by rw [h2, Matrix.mulVec_zero, add_zero]

end Pauli

namespace StabFrame

open Pauli

variable {ι ρ κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ρ] in
private theorem measProj_mul_adj_mulVec {F : StabFrame ι ρ κ} {P Q : Pauli ι} {i₀ : ρ}
    (h : ¬ Commute (F.gen i₀) P) (b : F2) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ fixedSpace (F.stabilizer : Set (Pauli ι))) :
    measProj P b *ᵥ (toMatrix Q *ᵥ ψ) =
      toMatrix (if Commute Q P then Q else Q * F.gen i₀) *ᵥ (measProj P b *ᵥ ψ) := by
  by_cases hQP : Commute Q P
  · simp only [hQP, ↓reduceIte]
    rw [Matrix.mulVec_mulVec, ← (commute_toMatrix_measProj hQP b).eq, ← Matrix.mulVec_mulVec]
  · simp only [hQP, ↓reduceIte]
    have hform0 : Symp.form (F.gen i₀).toSymp P.toSymp = 1 :=
      F2.eq_one_of_ne_zero fun h0 => h (Pauli.commute_iff.2 h0)
    have hformQ : Symp.form Q.toSymp P.toSymp = 1 :=
      F2.eq_one_of_ne_zero fun h0 => hQP (Pauli.commute_iff.2 h0)
    have hQMP : Commute (Q * F.gen i₀) P := by
      rw [Pauli.commute_iff, GenPauli.toSymp_mul, map_add, LinearMap.add_apply, hformQ, hform0,
        F2.add_self]
    calc measProj P b *ᵥ (toMatrix Q *ᵥ ψ)
        = measProj P b *ᵥ (toMatrix Q *ᵥ (toMatrix (F.gen i₀) *ᵥ ψ)) := by
          rw [hψ _ (F.gen_mem_stabilizer i₀)]
      _ = (measProj P b * toMatrix (Q * F.gen i₀)) *ᵥ ψ := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← map_mul]
      _ = (toMatrix (Q * F.gen i₀) * measProj P b) *ᵥ ψ := by
          rw [(commute_toMatrix_measProj hQMP b).eq]
      _ = toMatrix (Q * F.gen i₀) *ᵥ (measProj P b *ᵥ ψ) := by
          rw [← Matrix.mulVec_mulVec]

/-- The logical `X` operators after the measurement, given by the rule of Theorem 6.6, act on
the state after the measurement as the old ones acted before it: `Π X̄_j ψ = X̄'_j Π ψ` for
`ψ` in the code space (Gottesman, Theorem 6.6, p. 98, step 6). -/
theorem IsValid.measProj_mul_logX_mulVec {F : StabFrame ι ρ κ} (hF : F.IsValid) {P : Pauli ι}
    (hP : P.IsHermitian) {i₀ : ρ} (h : ¬ Commute (F.gen i₀) P) (b : F2) (j : κ)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (F.stabilizer : Set (Pauli ι))) :
    measProj P b *ᵥ (toMatrix (F.logX j) *ᵥ ψ) =
      toMatrix ((F.measure P i₀ b).logX j) *ᵥ (measProj P b *ᵥ ψ) :=
  (fun _ _ => measProj_mul_adj_mulVec h b hψ) hF hP

/-- The logical `Z` operators after the measurement, given by the rule of Theorem 6.6, act on
the state after the measurement as the old ones acted before it (Gottesman, Theorem 6.6,
p. 98, step 5). -/
theorem IsValid.measProj_mul_logZ_mulVec {F : StabFrame ι ρ κ} (hF : F.IsValid) {P : Pauli ι}
    (hP : P.IsHermitian) {i₀ : ρ} (h : ¬ Commute (F.gen i₀) P) (b : F2) (j : κ)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (F.stabilizer : Set (Pauli ι))) :
    measProj P b *ᵥ (toMatrix (F.logZ j) *ᵥ ψ) =
      toMatrix ((F.measure P i₀ b).logZ j) *ᵥ (measProj P b *ᵥ ψ) :=
  (fun _ _ => measProj_mul_adj_mulVec h b hψ) hF hP

end StabFrame

/-! ### The Gottesman-Knill theorem -/

namespace StabCircuit

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator applied to the state by an adaptive stabilizer circuit when the measurement
outcomes are the list `bs`: the product of the gate matrices and of the projections of the
outcomes along the branch selected by `bs`. It is zero when `bs` is not exactly the list of
outcomes of a branch. The probability of the outcomes `bs` on the unit vector `ψ` is the squared
norm of `branchOp C bs *ᵥ ψ`, and that vector is the unnormalized final state. -/
noncomputable def branchOp : StabCircuit ι → List F2 → Matrix (ι → F2) (ι → F2) ℂ
  | done, [] => 1
  | done, _ :: _ => 0
  | gate g next, bs => branchOp next bs * g.toMatrix
  | measure _ _, [] => 0
  | measure P next, b :: bs => branchOp (next b) bs * measProj P b

/-- **The Gottesman-Knill theorem**, as correctness of the stabilizer simulation. Let `C` be an
adaptive circuit of Clifford gates and measurements of Hermitian Pauli operators, `S` a subgroup
of the Pauli group and `ψ` a vector fixed by `S`. If the simulation `StabCircuit.sim` of the
branch with outcomes `bs` returns the probability `w` and the group `S'`, then the unnormalized
final state `branchOp C bs *ᵥ ψ` of that branch has squared norm `w ⟨ψ, ψ⟩` and is fixed by
`S'`. For a stabilizer state (`S` of size `2^n`) the simulation always returns a result
(`StabCircuit.isSome_sim`), so the outcome distribution and the final stabilizer state of every
such circuit are computed by manipulating Pauli operators (Gottesman, Theorem 6.7, p. 99).

**Book ambiguity:** the book states that "there is an efficient classical simulation of the
circuit", without defining simulation or efficiency. This statement is the correctness of the
simulation of Procedure 6.4; the cost is bounded in `FTQCLean.Clifford.TableauSim`. -/
theorem sim_spec (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C bs *ᵥ ψ ∈ fixedSpace (S' : Set (Pauli ι)) := by
  induction C generalizing S bs w S' ψ with
  | done =>
    cases bs with
    | nil =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp, hψ]
    | cons b bs =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp]
  | gate g next ih =>
    let f : Pauli ι →* Pauli ι :=
      ((PauliAut.toMulAut g.toPauliAut : Pauli ι ≃* Pauli ι) : Pauli ι →* Pauli ι)
    have hmap : (fixedSpace (S : Set (Pauli ι))).map g.toMatrix.mulVecLin =
        fixedSpace ((S.map f : Subgroup (Pauli ι)) : Set (Pauli ι)) := by
      rw [Subgroup.coe_map]
      exact Pauli.map_fixedSpace_of_forall_mul_eq g.toMatrix_mem_unitaryGroup g.toPauliAut
        (fun P => by rw [CliffordGate.toPauliAut_apply, g.toMatrix_mul_toMatrix])
        (S : Set (Pauli ι))
    have hψ' : g.toMatrix *ᵥ ψ ∈ fixedSpace ((S.map f : Subgroup (Pauli ι)) : Set (Pauli ι)) :=
      hmap ▸ ⟨ψ, hψ, rfl⟩
    have hunit : g.toMatrixᴴ * g.toMatrix = 1 :=
      Unitary.star_mul_self_of_mem g.toMatrix_mem_unitaryGroup
    obtain ⟨hprob, hmem⟩ := ih hC (S.map f) bs h hψ'
    refine ⟨?_, ?_⟩
    · rw [branchOp, ← Matrix.mulVec_mulVec, hprob,
        Matrix.star_mulVec_dotProduct_mulVec_of_isometry hunit]
    · rw [branchOp, ← Matrix.mulVec_mulVec]
      exact hmem
  | measure P next ih =>
    cases bs with
    | nil =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp]
    | cons b bs =>
      obtain ⟨hP, hnext⟩ := hC
      simp only [sim] at h
      split_ifs at h with h1 h2 h3
      · have hproj : measProj P b *ᵥ ψ = ψ := measProj_mulVec_of_mem h1 hψ
        simpa [branchOp, ← Matrix.mulVec_mulVec, hproj] using ih b (hnext b) S bs h hψ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hproj : measProj P b *ᵥ ψ = 0 := measProj_mulVec_of_neg_mem h2 hψ
        simp [branchOp, ← Matrix.mulVec_mulVec, hproj]
      · obtain ⟨⟨w₀, S₀⟩, hsim, heq⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hψ' : measProj P b *ᵥ ψ ∈ fixedSpace (measureSubgroup S P b : Set (Pauli ι)) :=
          measProj_mulVec_mem hP b hψ
        obtain ⟨hprob, hmem⟩ := ih b (hnext b) (measureSubgroup S P b) bs hsim hψ'
        refine ⟨?_, ?_⟩
        · rw [branchOp, ← Matrix.mulVec_mulVec, hprob, star_measProj_mulVec hP h3 b hψ]
          push_cast
          ring
        · rw [branchOp, ← Matrix.mulVec_mulVec]
          exact hmem

/-- The probability computed by the stabilizer simulation is the probability of the outcomes
(Gottesman, Theorem 6.7, p. 99). -/
theorem star_branchOp_mulVec (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) :=
  (sim_spec C hC S bs h hψ).1

/-- The group computed by the stabilizer simulation fixes the final state (Gottesman, Theorem
6.7, p. 99). -/
theorem branchOp_mulVec_mem (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    branchOp C bs *ᵥ ψ ∈ fixedSpace (S' : Set (Pauli ι)) :=
  (sim_spec C hC S bs h hψ).2

end StabCircuit
