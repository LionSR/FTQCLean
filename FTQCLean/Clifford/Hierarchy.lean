/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Clifford.Matrix.Quotient

/-!
# The Clifford hierarchy

The Clifford hierarchy is the ascending chain `C_0 ⊆ C_1 ⊆ C_2 ⊆ C_3 ⊆ ⋯` of subsets of the
unitary group on the qubits `ι`:

* `C_0` consists of the global phases `c • 1`;
* `C_1` consists of the Pauli matrices times global phases;
* `C_2` is the Clifford group `Clifford ι`;
* for `k ≥ 1`, `C_{k+1}` consists of the unitaries that conjugate every Pauli operator into `C_k`.

Equivalently, for every `k : ℕ` (including `k = 0`), a unitary `U` lies in `C_{k+1}` if and only
if its group commutator `U P U⁻¹ P⁻¹` with every Pauli operator `P` lies in `C_k`.

The levels `C_0`, `C_1` and `C_2` are subgroups of the unitary group. Higher levels are not
closed under multiplication in general, but every level `C_k` is preserved by conjugation by the
Clifford group, every level `C_k` with `k ≥ 1` is preserved by left and right multiplication by
`C_1`, and every level `C_k` with `k ≥ 2` is preserved by left and right multiplication by
`Clifford ι`.

The third level `C_3` contains the canonical non-Clifford gates needed for universal
fault-tolerant quantum computation, magic state distillation, and transversal non-Clifford gates:
the `T = R_{π/8}` gate on one qubit and the controlled-controlled-`Z` gate `CCZ` on three
distinct qubits. Both are proved to lie in `C_3 \ C_2`.

Phases. Following `FTQCLean.Clifford.Matrix.Gates`, the phase gate is
`R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})` and the `T` gate is `R_{π/8} = diag(e^{-iπ/8}, e^{iπ/8})`,
both of determinant one. With this normalization `T² = R_{π/4}` and `T X T† = R_{π/4} X` hold
exactly with no global phase (whereas with `diag(1, i) = e^{iπ/4} R_{π/4}` a phase `e^{-iπ/4}`
appears).

Source: Gottesman, Chapter 13 (Section 13.2, the Clifford hierarchy) and Section 6.1.3 (eq. (6.7)
for `R_{π/8}`).

## Main definitions

* `Clifford.hierarchy`: the levels `C_k` of the Clifford hierarchy in `Matrix.unitaryGroup`.
* `Clifford.tGate`: the `T = R_{π/8}` gate on a qubit.
* `Clifford.ccz`: the controlled-controlled-`Z` gate on three qubits.

## Main statements

* `Clifford.mem_hierarchy_zero_iff`, `Clifford.mem_hierarchy_one_iff`,
  `Clifford.mem_hierarchy_two_iff`: identification of `C_0`, `C_1`, `C_2 = Clifford ι`.
* `Clifford.mem_hierarchy_succ_iff_commutator`: uniform commutator characterization for all `k`.
* `Clifford.hierarchy_mono`, `Clifford.conj_mem_hierarchy_of_mem_clifford`,
  `Clifford.mul_mem_hierarchy_of_clifford_left`, `Clifford.mul_mem_hierarchy_of_clifford_right`:
  monotonicity and closure under Clifford conjugation and multiplication.
* `Clifford.tGate_mem_hierarchy_three`, `Clifford.tGate_notMem_clifford`: `T ∈ C_3 \ C_2`.
* `Clifford.ccz_mem_hierarchy_three`, `Clifford.ccz_notMem_clifford`: `CCZ ∈ C_3 \ C_2`.
* `Clifford.hierarchy_zero_ssubset_one`, `Clifford.hierarchy_one_ssubset_two`,
  `Clifford.hierarchy_two_ssubset_three`: strict inclusions `C_0 ⊊ C_1 ⊊ C_2 ⊊ C_3`.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definition of the Clifford hierarchy -/

/-- The `k`-th level `C_k` of the Clifford hierarchy on the qubits `ι`, as a subset of the
unitary group of the register (Gottesman, Section 13.2):
* `C_0` is the set of global phases `c • 1`;
* `C_1` is the set of Pauli matrices times global phases;
* `C_{k+2}` is the set of unitaries conjugating every Pauli operator into `C_{k+1}`. -/
def hierarchy (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ℕ → Set (Matrix.unitaryGroup (ι → F2) ℂ)
  | 0 => {U | ∃ c : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • 1}
  | 1 => {U | ∃ (c : ℂ) (Q : Pauli ι),
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Pauli.toMatrix Q}
  | k + 2 => {U | ∀ P : Pauli ι, U * Pauli.toUnitary P * U⁻¹ ∈ hierarchy ι (k + 1)}

/-- Level `0` of the Clifford hierarchy consists of the global phases. -/
theorem mem_hierarchy_zero_iff {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 0 ↔ ∃ c : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • 1 :=
  Iff.rfl

/-- Level `1` of the Clifford hierarchy consists of the Pauli matrices times global phases. -/
theorem mem_hierarchy_one_iff {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 1 ↔
      ∃ (c : ℂ) (Q : Pauli ι), (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Pauli.toMatrix Q :=
  Iff.rfl

/-- Unfolding of level `k + 2` of the Clifford hierarchy. -/
theorem mem_hierarchy_add_two_iff {k : ℕ} {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι (k + 2) ↔
      ∀ P : Pauli ι, U * Pauli.toUnitary P * U⁻¹ ∈ hierarchy ι (k + 1) :=
  Iff.rfl

private theorem coe_inv_unitary (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose]
  rfl

private theorem coe_conj_toUnitary (U : Matrix.unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  rw [← coe_inv_unitary]
  rfl

private theorem star_mul_self_eq_one_of_eq_smul_toMatrix {U : Matrix.unitaryGroup (ι → F2) ℂ}
    {c : ℂ} {Q : Pauli ι} (hU : (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Pauli.toMatrix Q) :
    star c * c = 1 := by
  have h1 := conjTranspose_mul_self U
  rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one] at h1
  simpa using congrFun (congrFun h1 0) 0

private theorem exists_phaseChar_of_sq_eq_one_or_neg_one {c : ℂ}
    (hc : c * c = 1 ∨ c * c = -1) : ∃ k : ZMod 4, c = Pauli.phaseChar k := by
  rcases hc with h1 | hneg
  · have hmul : (c - 1) * (c + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hmul with h | h
    · exact ⟨0, by simp [sub_eq_zero.mp h]⟩
    · exact ⟨2, by rw [phaseChar_two]; linear_combination h⟩
  · have hmul : (c - Complex.I) * (c + Complex.I) = 0 := by
      calc (c - Complex.I) * (c + Complex.I) = c * c - Complex.I ^ 2 := by ring
        _ = 0 := by rw [hneg, Complex.I_sq]; ring
    rcases mul_eq_zero.mp hmul with h | h
    · exact ⟨1, by rw [phaseChar_one]; exact sub_eq_zero.mp h⟩
    · exact ⟨3, by rw [phaseChar_three]; linear_combination h⟩

/-! ### Characterization of levels 1 and 2 -/

/-- A unitary lies in `C_1` if and only if it conjugates every Pauli matrix to itself or its
negative. -/
theorem mem_hierarchy_one_iff_conj_eq_or_neg {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 1 ↔
      ∀ P : Pauli ι,
        (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
            (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = Pauli.toMatrix P ∨
          (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
            (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = -Pauli.toMatrix P := by
  constructor
  · rintro ⟨c, Q, hU⟩ P
    have hc : star c * c = 1 := star_mul_self_eq_one_of_eq_smul_toMatrix hU
    have hconj : (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = Pauli.toMatrix (Q * P * Q⁻¹) := by
      rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hc, one_smul, conjTranspose_toMatrix, map_mul, map_mul]
    rw [hconj]
    rcases Pauli.commute_or_mul_eq_neg_mul Q P with hcomm | hanti
    · left
      rw [hcomm.eq, mul_inv_cancel_right]
    · right
      rw [hanti, neg_mul, mul_inv_cancel_right, toMatrix_neg]
  · intro h
    exact exists_smul_toMatrix_of_conj_eq_or_neg U.property h

/-- Level `2` of the Clifford hierarchy is the Clifford group `Clifford ι`. -/
theorem mem_hierarchy_two_iff {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 2 ↔ U ∈ Clifford ι := by
  rw [mem_hierarchy_add_two_iff, Clifford.mem_iff]
  constructor
  · intro h P
    obtain ⟨c, Q, hPQ⟩ := h P
    rw [coe_conj_toUnitary] at hPQ
    have hsq : (U : Matrix (ι → F2) (ι → F2) ℂ) * (Pauli.toMatrix P * Pauli.toMatrix P) *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
        (c * c) • (Pauli.toMatrix Q * Pauli.toMatrix Q) := by
      calc (U : Matrix (ι → F2) (ι → F2) ℂ) * (Pauli.toMatrix P * Pauli.toMatrix P) *
            (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ
          = ((U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
              (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) *
            ((U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
              (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ, conjTranspose_mul_self,
                Matrix.one_mul]
        _ = (c • Pauli.toMatrix Q) * (c • Pauli.toMatrix Q) := by rw [hPQ]
        _ = (c * c) • (Pauli.toMatrix Q * Pauli.toMatrix Q) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hP2 : Pauli.toMatrix P * Pauli.toMatrix P = 1 ∨
        Pauli.toMatrix P * Pauli.toMatrix P = -1 := by
      rw [← map_mul]
      rcases Pauli.mul_self_eq_one_or P with hP | hP <;> rw [hP]
      · left; exact map_one _
      · right; rw [toMatrix_neg, map_one]
    have hQ2 : Pauli.toMatrix Q * Pauli.toMatrix Q = 1 ∨
        Pauli.toMatrix Q * Pauli.toMatrix Q = -1 := by
      rw [← map_mul]
      rcases Pauli.mul_self_eq_one_or Q with hQ | hQ <;> rw [hQ]
      · left; exact map_one _
      · right; rw [toMatrix_neg, map_one]
    have hc2 : c * c = 1 ∨ c * c = -1 := by
      rcases hP2 with hP2 | hP2 <;> rcases hQ2 with hQ2 | hQ2 <;>
        rw [hP2, hQ2] at hsq
      · left
        rw [Matrix.mul_one, mul_conjTranspose_self] at hsq
        simpa using (congrFun (congrFun hsq 0) 0).symm
      · right
        rw [Matrix.mul_one, mul_conjTranspose_self, smul_neg] at hsq
        have h0 := congrFun (congrFun hsq 0) 0
        simp at h0
        linear_combination h0
      · right
        rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, mul_conjTranspose_self] at hsq
        have h0 := congrFun (congrFun hsq 0) 0
        simp at h0
        exact h0.symm
      · left
        rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, mul_conjTranspose_self, smul_neg] at hsq
        have h0 := congrFun (congrFun hsq 0) 0
        simp at h0
        exact h0.symm
    obtain ⟨k, rfl⟩ := exists_phaseChar_of_sq_eq_one_or_neg_one hc2
    refine ⟨Pauli.scalar k * Q, ?_⟩
    rw [hPQ, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, phaseChar_apply]
  · intro h P
    obtain ⟨Q, hQ⟩ := h P
    exact ⟨1, Q, by rw [coe_conj_toUnitary, hQ, one_smul]⟩

/-- Level `3` of the Clifford hierarchy consists of the unitaries that conjugate every Pauli
operator into the Clifford group. -/
theorem mem_hierarchy_three_iff {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 3 ↔ ∀ P : Pauli ι, U * Pauli.toUnitary P * U⁻¹ ∈ Clifford ι := by
  rw [mem_hierarchy_add_two_iff]
  simp only [Nat.reduceAdd, mem_hierarchy_two_iff]

/-! ### Structural properties -/

/-- The identity unitary lies in `C_0`. -/
theorem one_mem_hierarchy_zero : (1 : Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι 0 :=
  ⟨1, (one_smul ℂ _).symm⟩

/-- Global phases are central in the unitary group. -/
theorem commute_of_mem_hierarchy_zero {S : Matrix.unitaryGroup (ι → F2) ℂ}
    (hS : S ∈ hierarchy ι 0) (X : Matrix.unitaryGroup (ι → F2) ℂ) : S * X = X * S := by
  obtain ⟨c, hc⟩ := hS
  apply Subtype.ext
  change (S : Matrix (ι → F2) (ι → F2) ℂ) * (X : Matrix (ι → F2) (ι → F2) ℂ) =
    (X : Matrix (ι → F2) (ι → F2) ℂ) * (S : Matrix (ι → F2) (ι → F2) ℂ)
  rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- Level `0` is closed under inversion. -/
theorem inv_mem_hierarchy_zero {S : Matrix.unitaryGroup (ι → F2) ℂ}
    (hS : S ∈ hierarchy ι 0) : S⁻¹ ∈ hierarchy ι 0 := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨star c, by rw [coe_inv_unitary, hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]⟩

/-- Level `0` is closed under multiplication. -/
theorem mul_mem_hierarchy_zero {S T : Matrix.unitaryGroup (ι → F2) ℂ}
    (hS : S ∈ hierarchy ι 0) (hT : T ∈ hierarchy ι 0) : S * T ∈ hierarchy ι 0 := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨d, hd⟩ := hT
  refine ⟨c * d, ?_⟩
  change (S : Matrix (ι → F2) (ι → F2) ℂ) * (T : Matrix (ι → F2) (ι → F2) ℂ) = _
  rw [hc, hd, Matrix.smul_mul, Matrix.one_mul, smul_smul]

/-- Left multiplication by a global phase preserves every level of the Clifford hierarchy. -/
theorem mul_mem_hierarchy_of_mem_zero_left {k : ℕ} {S U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hS : S ∈ hierarchy ι 0) (hU : U ∈ hierarchy ι k) : S * U ∈ hierarchy ι k := by
  cases k with
  | zero => exact mul_mem_hierarchy_zero hS hU
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨c, hc⟩ := hS
      obtain ⟨d, Q, hd⟩ := hU
      refine ⟨c * d, Q, ?_⟩
      change (S : Matrix (ι → F2) (ι → F2) ℂ) * (U : Matrix (ι → F2) (ι → F2) ℂ) = _
      rw [hc, hd, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    | succ k =>
      intro P
      have hconj : (S * U) * Pauli.toUnitary P * (S * U)⁻¹ =
          U * Pauli.toUnitary P * U⁻¹ := by
        calc (S * U) * Pauli.toUnitary P * (S * U)⁻¹
            = S * (U * Pauli.toUnitary P * U⁻¹) * S⁻¹ := by group
          _ = (U * Pauli.toUnitary P * U⁻¹) * S * S⁻¹ := by
                rw [commute_of_mem_hierarchy_zero hS]
          _ = U * Pauli.toUnitary P * U⁻¹ := mul_inv_cancel_right _ _
      rw [hconj]
      exact hU P

/-- Right multiplication by a global phase preserves every level of the Clifford hierarchy. -/
theorem mul_mem_hierarchy_of_mem_zero_right {k : ℕ} {U S : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ hierarchy ι k) (hS : S ∈ hierarchy ι 0) : U * S ∈ hierarchy ι k := by
  rw [← commute_of_mem_hierarchy_zero hS U]
  exact mul_mem_hierarchy_of_mem_zero_left hS hU

/-- Every Pauli unitary lies in `C_1`. -/
theorem toUnitary_mem_hierarchy_one (P : Pauli ι) : Pauli.toUnitary P ∈ hierarchy ι 1 :=
  ⟨1, P, by simp⟩

/-- Level `1` is closed under inversion. -/
theorem inv_mem_hierarchy_one {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ hierarchy ι 1) : U⁻¹ ∈ hierarchy ι 1 := by
  obtain ⟨c, Q, hc⟩ := hU
  exact ⟨star c, Q⁻¹, by
    rw [coe_inv_unitary, hc, Matrix.conjTranspose_smul, conjTranspose_toMatrix]⟩

/-- Level `1` is closed under multiplication. -/
theorem mul_mem_hierarchy_one {U V : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ hierarchy ι 1) (hV : V ∈ hierarchy ι 1) : U * V ∈ hierarchy ι 1 := by
  obtain ⟨c, P, hP⟩ := hU
  obtain ⟨d, Q, hQ⟩ := hV
  refine ⟨c * d, P * Q, ?_⟩
  change (U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ) = _
  rw [hP, hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]

/-- Each level of the Clifford hierarchy is contained in the next: `C_k ⊆ C_{k+1}`. -/
theorem hierarchy_subset_succ (k : ℕ) : hierarchy ι k ⊆ hierarchy ι (k + 1) := by
  induction k with
  | zero =>
    rintro U ⟨c, hc⟩
    exact ⟨c, 1, by simpa using hc⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro U hU
      rw [mem_hierarchy_two_iff, Clifford.mem_iff]
      intro P
      rcases mem_hierarchy_one_iff_conj_eq_or_neg.mp hU P with hP | hP
      · exact ⟨P, hP⟩
      · exact ⟨-P, by rw [toMatrix_neg]; exact hP⟩
    | succ k =>
      intro U hU P
      exact ih (hU P)

/-- The Clifford hierarchy is monotone: `k ≤ l → C_k ⊆ C_l`. -/
theorem hierarchy_mono {k l : ℕ} (h : k ≤ l) : hierarchy ι k ⊆ hierarchy ι l :=
  monotone_nat_of_le_succ (hierarchy_subset_succ (ι := ι)) h

/-- The identity unitary lies in every level of the Clifford hierarchy. -/
theorem one_mem_hierarchy (k : ℕ) : (1 : Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι k :=
  hierarchy_mono (Nat.zero_le k) one_mem_hierarchy_zero

/-- Every Pauli unitary lies in `C_k` for all `k ≥ 1`. -/
theorem toUnitary_mem_hierarchy {k : ℕ} (hk : 1 ≤ k) (P : Pauli ι) :
    Pauli.toUnitary P ∈ hierarchy ι k :=
  hierarchy_mono hk (toUnitary_mem_hierarchy_one P)

/-- Every Clifford unitary lies in `C_k` for all `k ≥ 2`. -/
theorem clifford_subset_hierarchy {k : ℕ} (hk : 2 ≤ k) :
    (Clifford ι : Set (Matrix.unitaryGroup (ι → F2) ℂ)) ⊆ hierarchy ι k :=
  fun _ hU => hierarchy_mono hk (mem_hierarchy_two_iff.mpr hU)

private theorem clifford_conj_toUnitary {C : Matrix.unitaryGroup (ι → F2) ℂ}
    (hC : C ∈ Clifford ι) (P : Pauli ι) :
    C * Pauli.toUnitary P * C⁻¹ = Pauli.toUnitary (conjAut ⟨C, hC⟩ P) := by
  apply Subtype.ext
  rw [coe_conj_toUnitary, Pauli.coe_toUnitary, toMatrix_conjAut]

/-- Conjugation by a Clifford unitary preserves every level of the Clifford hierarchy. -/
theorem conj_mem_hierarchy_of_mem_clifford {k : ℕ} {C U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hC : C ∈ Clifford ι) (hU : U ∈ hierarchy ι k) : C * U * C⁻¹ ∈ hierarchy ι k := by
  induction k generalizing U with
  | zero =>
    rw [← commute_of_mem_hierarchy_zero hU C, mul_inv_cancel_right]
    exact hU
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨c, Q, hQ⟩ := hU
      refine ⟨c, conjAut ⟨C, hC⟩ Q, ?_⟩
      change (C : Matrix (ι → F2) (ι → F2) ℂ) * (U : Matrix (ι → F2) (ι → F2) ℂ) *
          ((C⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = _
      rw [coe_inv_unitary, hQ, Matrix.mul_smul, Matrix.smul_mul, toMatrix_conjAut]
    | succ k =>
      intro P
      have hconj : (C * U * C⁻¹) * Pauli.toUnitary P * (C * U * C⁻¹)⁻¹ =
          C * (U * (C⁻¹ * Pauli.toUnitary P * C) * U⁻¹) * C⁻¹ := by
        group
      have hCinv : C⁻¹ * Pauli.toUnitary P * C =
          Pauli.toUnitary (conjAut ⟨C⁻¹, inv_mem hC⟩ P) := by
        simpa using clifford_conj_toUnitary (inv_mem hC) P
      rw [hconj, hCinv]
      exact ih (hU _)

/-- Left multiplication by a Clifford unitary preserves `C_k` for all `k ≥ 2`. -/
theorem mul_mem_hierarchy_of_clifford_left {k : ℕ} (hk : 2 ≤ k)
    {C U : Matrix.unitaryGroup (ι → F2) ℂ} (hC : C ∈ Clifford ι) (hU : U ∈ hierarchy ι k) :
    C * U ∈ hierarchy ι k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro P
  have hconj : (C * U) * Pauli.toUnitary P * (C * U)⁻¹ =
      C * (U * Pauli.toUnitary P * U⁻¹) * C⁻¹ := by
    group
  rw [hconj]
  exact conj_mem_hierarchy_of_mem_clifford hC (hU P)

/-- Right multiplication by a Clifford unitary preserves `C_k` for all `k ≥ 2`. -/
theorem mul_mem_hierarchy_of_clifford_right {k : ℕ} (hk : 2 ≤ k)
    {U C : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ hierarchy ι k) (hC : C ∈ Clifford ι) :
    U * C ∈ hierarchy ι k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro P
  have hconj : (U * C) * Pauli.toUnitary P * (U * C)⁻¹ =
      U * (C * Pauli.toUnitary P * C⁻¹) * U⁻¹ := by
    group
  rw [hconj, clifford_conj_toUnitary hC P]
  exact hU _

/-- Left multiplication by an element of `C_1` preserves `C_k` for all `k ≥ 1`. -/
theorem mul_mem_hierarchy_of_mem_one_left {k : ℕ} (hk : 1 ≤ k)
    {V U : Matrix.unitaryGroup (ι → F2) ℂ} (hV : V ∈ hierarchy ι 1) (hU : U ∈ hierarchy ι k) :
    V * U ∈ hierarchy ι k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact mul_mem_hierarchy_one hV hU
  | succ m =>
    exact mul_mem_hierarchy_of_clifford_left (Nat.le_add_left 2 m)
      (mem_hierarchy_two_iff.mp (hierarchy_subset_succ 1 hV)) hU

/-- Right multiplication by an element of `C_1` preserves `C_k` for all `k ≥ 1`. -/
theorem mul_mem_hierarchy_of_mem_one_right {k : ℕ} (hk : 1 ≤ k)
    {U V : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ hierarchy ι k) (hV : V ∈ hierarchy ι 1) :
    U * V ∈ hierarchy ι k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact mul_mem_hierarchy_one hU hV
  | succ m =>
    exact mul_mem_hierarchy_of_clifford_right (Nat.le_add_left 2 m) hU
      (mem_hierarchy_two_iff.mp (hierarchy_subset_succ 1 hV))

/-- Uniform commutator characterization of the Clifford hierarchy: for every `k : ℕ` (including
`k = 0`), a unitary `U` belongs to `C_{k+1}` if and only if its commutator `U P U⁻¹ P⁻¹` with
every Pauli operator `P` belongs to `C_k`. -/
theorem mem_hierarchy_succ_iff_commutator {k : ℕ} {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι (k + 1) ↔
      ∀ P : Pauli ι,
        U * Pauli.toUnitary P * U⁻¹ * (Pauli.toUnitary P)⁻¹ ∈ hierarchy ι k := by
  cases k with
  | zero =>
    rw [mem_hierarchy_one_iff_conj_eq_or_neg]
    constructor
    · intro h P
      rcases h P with hP | hP
      · refine ⟨1, ?_⟩
        change ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
            Matrix (ι → F2) (ι → F2) ℂ) *
            (((Pauli.toUnitary P)⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
              Matrix (ι → F2) (ι → F2) ℂ) = 1 • 1
        rw [coe_conj_toUnitary, hP, coe_inv_unitary, Pauli.coe_toUnitary, conjTranspose_toMatrix,
          ← map_mul, mul_inv_cancel, map_one, one_smul]
      · refine ⟨-1, ?_⟩
        change ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
            Matrix (ι → F2) (ι → F2) ℂ) *
            (((Pauli.toUnitary P)⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
              Matrix (ι → F2) (ι → F2) ℂ) = (-1 : ℂ) • 1
        rw [coe_conj_toUnitary, hP, coe_inv_unitary, Pauli.coe_toUnitary, Matrix.neg_mul,
          conjTranspose_toMatrix, ← map_mul, mul_inv_cancel, map_one, neg_one_smul]
    · intro h P
      obtain ⟨c, hc⟩ := h P
      have hconj : (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
          (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = c • Pauli.toMatrix P := by
        have hmul := congrArg (· * Pauli.toMatrix P) hc
        change ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
            Matrix (ι → F2) (ι → F2) ℂ) *
            (((Pauli.toUnitary P)⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
              Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P =
            (c • (1 : Matrix (ι → F2) (ι → F2) ℂ)) * Pauli.toMatrix P at hmul
        rw [coe_conj_toUnitary, coe_inv_unitary, Pauli.coe_toUnitary, Matrix.mul_assoc,
          conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul] at hmul
        exact hmul
      have hsq : (U : Matrix (ι → F2) (ι → F2) ℂ) * (Pauli.toMatrix P * Pauli.toMatrix P) *
          (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
          (c * c) • (Pauli.toMatrix P * Pauli.toMatrix P) := by
        calc (U : Matrix (ι → F2) (ι → F2) ℂ) * (Pauli.toMatrix P * Pauli.toMatrix P) *
              (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ
            = ((U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
                (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) *
              ((U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P *
                (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ, conjTranspose_mul_self,
                  Matrix.one_mul]
          _ = (c • Pauli.toMatrix P) * (c • Pauli.toMatrix P) := by rw [hconj]
          _ = (c * c) • (Pauli.toMatrix P * Pauli.toMatrix P) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hc2 : c * c = 1 := by
        rw [← map_mul] at hsq
        rcases Pauli.mul_self_eq_one_or P with hP | hP <;> rw [hP] at hsq
        · rw [map_one, Matrix.mul_one, mul_conjTranspose_self] at hsq
          simpa using (congrFun (congrFun hsq 0) 0).symm
        · rw [toMatrix_neg, map_one, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
            mul_conjTranspose_self, smul_neg] at hsq
          have h0 := congrFun (congrFun hsq 0) 0
          simp at h0
          exact h0.symm
      have hmul : (c - 1) * (c + 1) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp hmul with h1 | hneg
      · left; rw [hconj, sub_eq_zero.mp h1, one_smul]
      · right; rw [hconj, show c = -1 by linear_combination hneg, neg_one_smul]
  | succ k =>
    rw [mem_hierarchy_add_two_iff]
    constructor
    · intro h P
      exact mul_mem_hierarchy_of_mem_one_right (Nat.succ_pos k) (h P)
        (inv_mem_hierarchy_one (toUnitary_mem_hierarchy_one P))
    · intro h P
      have h1 := mul_mem_hierarchy_of_mem_one_right (Nat.succ_pos k) (h P)
        (toUnitary_mem_hierarchy_one P)
      rwa [inv_mul_cancel_right] at h1

/-- For `k ≥ 1`, a unitary lies in `C_{k+1}` if and only if it conjugates every element of `C_1`
(including arbitrary global phases) into `C_k`. -/
theorem mem_hierarchy_add_two_iff_forall_mem_one {k : ℕ}
    {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι (k + 2) ↔
      ∀ V ∈ hierarchy ι 1, U * V * U⁻¹ ∈ hierarchy ι (k + 1) := by
  constructor
  · intro hU V hV
    obtain ⟨c, Q, hQ⟩ := hV
    have hc : star c * c = 1 := star_mul_self_eq_one_of_eq_smul_toMatrix hQ
    let S : Matrix.unitaryGroup (ι → F2) ℂ :=
      ⟨c • 1, by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          hc, one_smul]⟩
    have hS : S ∈ hierarchy ι 0 := ⟨c, rfl⟩
    have hVS : V = S * Pauli.toUnitary Q := by
      apply Subtype.ext
      change (V : Matrix (ι → F2) (ι → F2) ℂ) = (c • (1 : Matrix (ι → F2) (ι → F2) ℂ)) *
        Pauli.toMatrix Q
      rw [hQ, Matrix.smul_mul, Matrix.one_mul]
    have hconj : U * V * U⁻¹ = S * (U * Pauli.toUnitary Q * U⁻¹) := by
      rw [hVS, ← mul_assoc, ← commute_of_mem_hierarchy_zero hS U]
      group
    rw [hconj]
    exact mul_mem_hierarchy_of_mem_zero_left hS (hU Q)
  · intro h P
    exact h (Pauli.toUnitary P) (toUnitary_mem_hierarchy_one P)

/-- A unitary belongs to `C_3` if and only if it conjugates every `X i` and every `Z i` into the
Clifford group. -/
theorem mem_hierarchy_three_iff_generators {U : Matrix.unitaryGroup (ι → F2) ℂ} :
    U ∈ hierarchy ι 3 ↔
      (∀ i : ι, U * Pauli.toUnitary (Pauli.X i) * U⁻¹ ∈ Clifford ι) ∧
      (∀ i : ι, U * Pauli.toUnitary (Pauli.Z i) * U⁻¹ ∈ Clifford ι) := by
  rw [mem_hierarchy_three_iff]
  constructor
  · intro h
    exact ⟨fun i => h (Pauli.X i), fun i => h (Pauli.Z i)⟩
  · rintro ⟨hX, hZ⟩ P
    have hP : P ∈ Subgroup.closure
        ({Pauli.scalar 1} ∪ Set.range Pauli.X ∪ Set.range Pauli.Z : Set (Pauli ι)) := by
      rw [Pauli.closure_generators]
      trivial
    induction hP using Subgroup.closure_induction with
    | mem Q hQ =>
      rcases hQ with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · have hS : Pauli.toUnitary (Pauli.scalar 1 : Pauli ι) ∈ hierarchy ι 0 :=
          ⟨Complex.I ^ (1 : ZMod 4).val, by rw [Pauli.coe_toUnitary, toMatrix_scalar]⟩
        rw [← commute_of_mem_hierarchy_zero hS U, mul_inv_cancel_right]
        exact (ofPauli (Pauli.scalar 1)).property
      · exact hX i
      · exact hZ i
    | one =>
      rw [map_one, mul_one, mul_inv_cancel]
      exact one_mem _
    | mul Q R _ _ ihQ ihR =>
      have hmul : U * Pauli.toUnitary (Q * R) * U⁻¹ =
          (U * Pauli.toUnitary Q * U⁻¹) * (U * Pauli.toUnitary R * U⁻¹) := by
        rw [map_mul]
        group
      rw [hmul]
      exact mul_mem ihQ ihR
    | inv Q _ ihQ =>
      have hinv : U * Pauli.toUnitary Q⁻¹ * U⁻¹ = (U * Pauli.toUnitary Q * U⁻¹)⁻¹ := by
        rw [map_inv]
        group
      rw [hinv]
      exact inv_mem ihQ

/-! ### Standard Clifford gates in `C_2 \ C_1` -/

/-- The Hadamard gate belongs to the Clifford group. -/
theorem hadamard_mem_clifford (j : ι) :
    (⟨hadamard j, hadamard_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (hadamard_mem_unitaryGroup j) (PauliAut.hadamard j)
    (hadamard_mul_toMatrix j)).1

/-- The phase gate `R_{π/4}` belongs to the Clifford group. -/
theorem phaseGate_mem_clifford (j : ι) :
    (⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (rot_mem_unitaryGroup (Real.pi / 4) j)
    (PauliAut.phaseGate j) (phaseGate_mul_toMatrix j)).1

/-- The controlled-`Z` gate on distinct qubits belongs to the Clifford group. -/
theorem cz_mem_clifford {a b : ι} (h : a ≠ b) :
    (⟨cz a b, cz_mem_unitaryGroup a b⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (cz_mem_unitaryGroup a b) (PauliAut.cz a b h)
    (cz_mul_toMatrix a b h)).1

/-- The Hadamard gate is not in `C_1`. -/
theorem hadamard_notMem_hierarchy_one (j : ι) :
    (⟨hadamard j, hadamard_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉
      hierarchy ι 1 := by
  intro hmem
  have hconj : hadamard j * Pauli.toMatrix (Pauli.X j) * (hadamard j)ᴴ =
      Pauli.toMatrix (Pauli.Z j) := by
    rw [hadamard_mul_toMatrix, PauliAut.hadamard_X, Matrix.mul_assoc,
      mul_conjTranspose_self ⟨hadamard j, hadamard_mem_unitaryGroup j⟩, Matrix.mul_one]
  rcases mem_hierarchy_one_iff_conj_eq_or_neg.mp hmem (Pauli.X j) with h | h
  · have hEq : (Pauli.Z j : Pauli ι) = Pauli.X j :=
      Pauli.toMatrix_injective (hconj.symm.trans h)
    have h0 := congrFun (congrArg GenPauli.x hEq) j
    simp at h0
  · have hEq : (Pauli.Z j : Pauli ι) = -Pauli.X j :=
      Pauli.toMatrix_injective (hconj.symm.trans (h.trans (toMatrix_neg _).symm))
    have h0 := congrFun (congrArg GenPauli.x hEq) j
    simp at h0

/-- The phase gate `R_{π/4}` is not in `C_1`. -/
theorem phaseGate_notMem_hierarchy_one (j : ι) :
    (⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉
      hierarchy ι 1 := by
  intro hmem
  have hconj : phaseGate j * Pauli.toMatrix (Pauli.X j) * (phaseGate j)ᴴ =
      Pauli.toMatrix (Pauli.Y j) := by
    rw [phaseGate_mul_toMatrix, PauliAut.phaseGate_X, Matrix.mul_assoc,
      mul_conjTranspose_self ⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩, Matrix.mul_one]
  rcases mem_hierarchy_one_iff_conj_eq_or_neg.mp hmem (Pauli.X j) with h | h
  · have hEq : Pauli.Y j = Pauli.X j := Pauli.toMatrix_injective (hconj.symm.trans h)
    have h0 := congrFun (congrArg GenPauli.z hEq) j
    simp at h0
  · have hEq : Pauli.Y j = -Pauli.X j :=
      Pauli.toMatrix_injective (hconj.symm.trans (h.trans (toMatrix_neg _).symm))
    have h0 := congrFun (congrArg GenPauli.z hEq) j
    simp at h0

/-- The controlled-`Z` gate on distinct qubits is not in `C_1`. -/
theorem cz_notMem_hierarchy_one {a b : ι} (h : a ≠ b) :
    (⟨cz a b, cz_mem_unitaryGroup a b⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉ hierarchy ι 1 := by
  intro hmem
  have hconj : cz a b * Pauli.toMatrix (Pauli.X a) * (cz a b)ᴴ =
      Pauli.toMatrix (Pauli.X a * Pauli.Z b) := by
    rw [cz_mul_toMatrix a b h, PauliAut.cz_X_left a b h, Matrix.mul_assoc,
      mul_conjTranspose_self ⟨cz a b, cz_mem_unitaryGroup a b⟩, Matrix.mul_one]
  rcases mem_hierarchy_one_iff_conj_eq_or_neg.mp hmem (Pauli.X a) with hEq | hEq
  · have hP : (Pauli.X a * Pauli.Z b : Pauli ι) = Pauli.X a :=
      Pauli.toMatrix_injective (hconj.symm.trans hEq)
    have h0 := congrFun (congrArg GenPauli.z hP) b
    simp at h0
  · have hP : (Pauli.X a * Pauli.Z b : Pauli ι) = -Pauli.X a :=
      Pauli.toMatrix_injective (hconj.symm.trans (hEq.trans (toMatrix_neg _).symm))
    have h0 := congrFun (congrArg GenPauli.z hP) b
    simp at h0

/-! ### The `T` (`π/8`) gate in `C_3 \ C_2` -/

/-- The single-qubit rotation `rot θ j` as a diagonal matrix on the computational basis. -/
theorem rot_eq_diagonal (θ : ℝ) (j : ι) :
    rot θ j = Matrix.diagonal fun s : ι → F2 =>
      Complex.exp ((-1 : ℂ) ^ ((s j).val + 1) * θ * Complex.I) := by
  ext t s
  rw [rot, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_update_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp [Qubit.rot]
  · simp only [hts, ↓reduceIte]
    by_cases htj : t j = s j
    · have hex : ∃ i ∈ ({j}ᶜ : Finset ι), t i ≠ s i := by
        by_contra h
        push Not at h
        apply hts
        funext i
        by_cases hij : i = j
        · exact hij ▸ htj
        · exact h i (by simpa using hij)
      obtain ⟨i, hi, hti⟩ := hex
      rw [Finset.prod_eq_zero hi (by simp [hti]), mul_zero]
    · simp [Qubit.rot, htj]

/-- Rotations about the `Z` axis on the same qubit add their angles. -/
theorem rot_mul_rot (θ₁ θ₂ : ℝ) (j : ι) : rot θ₁ j * rot θ₂ j = rot (θ₁ + θ₂) j := by
  rw [rot_eq_diagonal, rot_eq_diagonal, rot_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The `T` (`π/8`) gate `R_{π/8} = diag(e^{-iπ/8}, e^{iπ/8})` on qubit `j`
(Gottesman, eq. (6.7), p. 89, and Section 13.2). -/
noncomputable def tGate (j : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  rot (Real.pi / 8) j

/-- The `T` gate is unitary. -/
theorem tGate_mem_unitaryGroup (j : ι) : tGate j ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  rot_mem_unitaryGroup (Real.pi / 8) j

/-- The square of the `T` gate is the phase gate `R_{π/4}`. -/
theorem tGate_mul_tGate (j : ι) : tGate j * tGate j = phaseGate j := by
  rw [tGate, phaseGate, rot_mul_rot]
  congr 1
  ring

/-- The `T` gate on qubit `j` commutes with every Pauli `Z` operator. -/
theorem tGate_mul_toMatrix_Z_of_any (j i : ι) :
    tGate j * Pauli.toMatrix (Pauli.Z i) = Pauli.toMatrix (Pauli.Z i) * tGate j := by
  ext t s
  rw [tGate, rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

/-- The `T` gate on qubit `j` commutes with `Z j`. -/
theorem tGate_mul_toMatrix_Z (j : ι) :
    tGate j * Pauli.toMatrix (Pauli.Z j) = Pauli.toMatrix (Pauli.Z j) * tGate j :=
  tGate_mul_toMatrix_Z_of_any j j

/-- The `T` gate on qubit `j` commutes with `X i` on any other qubit `i ≠ j`. -/
theorem tGate_mul_toMatrix_X_of_ne {j i : ι} (hij : i ≠ j) :
    tGate j * Pauli.toMatrix (Pauli.X i) = Pauli.toMatrix (Pauli.X i) * tGate j := by
  ext t s
  rw [tGate, rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

/-- Conjugation of `X j` by `T_j = R_{π/8}` yields `R_{π/4} X_j` (with no global phase, because
both `R_{π/8}` and `R_{π/4}` have determinant one). -/
theorem tGate_mul_toMatrix_X (j : ι) :
    tGate j * Pauli.toMatrix (Pauli.X j) =
      (phaseGate j * Pauli.toMatrix (Pauli.X j)) * tGate j := by
  ext t s
  rw [tGate, phaseGate, rot_eq_diagonal, rot_eq_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp only [mul_one, Pi.add_apply, Pi.single_eq_same, ← Complex.exp_add]
    congr 1
    rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;> rw [hs]
    · simp only [zero_add, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
        pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
    · simp only [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
  · simp

/-- Conjugation of `Y j` by `T_j = R_{π/8}` yields `R_{π/4} Y_j`. -/
theorem tGate_mul_toMatrix_Y (j : ι) :
    tGate j * Pauli.toMatrix (Pauli.Y j) =
      (phaseGate j * Pauli.toMatrix (Pauli.Y j)) * tGate j := by
  rw [Pauli.Y_eq, map_mul, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc (tGate j), tGate_mul_toMatrix_X, Matrix.mul_assoc (phaseGate j * _),
    tGate_mul_toMatrix_Z]
  simp only [Matrix.mul_assoc]

/-- The `T` gate belongs to the third level `C_3` of the Clifford hierarchy (Gottesman,
Section 13.2). -/
theorem tGate_mem_hierarchy_three (j : ι) :
    (⟨tGate j, tGate_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  let T : Matrix.unitaryGroup (ι → F2) ℂ := ⟨tGate j, tGate_mem_unitaryGroup j⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hij : i = j
    · subst hij
      let S : Matrix.unitaryGroup (ι → F2) ℂ :=
        ⟨phaseGate i, rot_mem_unitaryGroup (Real.pi / 4) i⟩
      have hconj : T * Pauli.toUnitary (Pauli.X i) * T⁻¹ = S * Pauli.toUnitary (Pauli.X i) := by
        apply Subtype.ext
        rw [coe_conj_toUnitary]
        change tGate i * Pauli.toMatrix (Pauli.X i) * (tGate i)ᴴ =
          phaseGate i * Pauli.toMatrix (Pauli.X i)
        rw [tGate_mul_toMatrix_X, Matrix.mul_assoc, mul_conjTranspose_self T, Matrix.mul_one]
      rw [hconj]
      exact mul_mem (phaseGate_mem_clifford i) (ofPauli (Pauli.X i)).property
    · have hconj : T * Pauli.toUnitary (Pauli.X i) * T⁻¹ = Pauli.toUnitary (Pauli.X i) := by
        apply Subtype.ext
        rw [coe_conj_toUnitary]
        change tGate j * Pauli.toMatrix (Pauli.X i) * (tGate j)ᴴ = Pauli.toMatrix (Pauli.X i)
        rw [tGate_mul_toMatrix_X_of_ne hij, Matrix.mul_assoc, mul_conjTranspose_self T,
          Matrix.mul_one]
      rw [hconj]
      exact (ofPauli (Pauli.X i)).property
  · have hconj : T * Pauli.toUnitary (Pauli.Z i) * T⁻¹ = Pauli.toUnitary (Pauli.Z i) := by
      apply Subtype.ext
      rw [coe_conj_toUnitary]
      change tGate j * Pauli.toMatrix (Pauli.Z i) * (tGate j)ᴴ = Pauli.toMatrix (Pauli.Z i)
      rw [tGate_mul_toMatrix_Z_of_any j i, Matrix.mul_assoc, mul_conjTranspose_self T,
        Matrix.mul_one]
    rw [hconj]
    exact (ofPauli (Pauli.Z i)).property

/-- The `T` gate is not in the Clifford group (`T ∈ C_3 \ C_2`). -/
theorem tGate_notMem_clifford (j : ι) :
    (⟨tGate j, tGate_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι := by
  intro hC
  let T : Matrix.unitaryGroup (ι → F2) ℂ := ⟨tGate j, tGate_mem_unitaryGroup j⟩
  let S : Matrix.unitaryGroup (ι → F2) ℂ := ⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩
  have h1 : T * Pauli.toUnitary (Pauli.X j) * T⁻¹ ∈ hierarchy ι 1 :=
    (mem_hierarchy_two_iff.mpr hC) (Pauli.X j)
  have hconj : T * Pauli.toUnitary (Pauli.X j) * T⁻¹ = S * Pauli.toUnitary (Pauli.X j) := by
    apply Subtype.ext
    rw [coe_conj_toUnitary]
    change tGate j * Pauli.toMatrix (Pauli.X j) * (tGate j)ᴴ =
      phaseGate j * Pauli.toMatrix (Pauli.X j)
    rw [tGate_mul_toMatrix_X, Matrix.mul_assoc, mul_conjTranspose_self T, Matrix.mul_one]
  rw [hconj] at h1
  have hS : S ∈ hierarchy ι 1 := by
    have hmul := mul_mem_hierarchy_one h1 (toUnitary_mem_hierarchy_one (Pauli.X j))
    have hX2 : Pauli.toUnitary (Pauli.X j) * Pauli.toUnitary (Pauli.X j) = 1 := by
      rw [← map_mul, Pauli.X_mul_X, map_one]
    rwa [mul_assoc, hX2, mul_one] at hmul
  exact phaseGate_notMem_hierarchy_one j hS

/-! ### The `CCZ` gate in `C_3 \ C_2` -/

/-- The controlled-controlled-`Z` gate on the qubits `a`, `b`, `c`: the diagonal matrix with entry
`-1` on computational basis states where all three bits are `1` (Gottesman, Section 13.2). -/
def ccz (a b c : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ ((s a).val * (s b).val * (s c).val)

omit [DecidableEq ι] in
/-- `CCZ` is symmetric in its first two qubits. -/
theorem ccz_comm_left (a b c : ι) : ccz a b c = ccz b a c := by
  unfold ccz
  congr 1
  funext s
  rw [mul_comm (s a).val (s b).val]

omit [DecidableEq ι] in
/-- `CCZ` is symmetric in its last two qubits. -/
theorem ccz_comm_right (a b c : ι) : ccz a b c = ccz a c b := by
  unfold ccz
  congr 1
  funext s
  rw [mul_right_comm]

omit [DecidableEq ι] in
/-- `CCZ` is Hermitian. -/
theorem ccz_conjTranspose (a b c : ι) : (ccz a b c)ᴴ = ccz a b c := by
  rw [ccz, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- `CCZ` is an involution. -/
theorem ccz_mul_self (a b c : ι) : ccz a b c * ccz a b c = 1 := by
  rw [ccz, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The controlled-controlled-`Z` gate is unitary. -/
theorem ccz_mem_unitaryGroup (a b c : ι) : ccz a b c ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ccz_conjTranspose, ccz_mul_self]

/-- `CCZ` commutes with every Pauli `Z` operator. -/
theorem ccz_mul_toMatrix_Z (a b c i : ι) :
    ccz a b c * Pauli.toMatrix (Pauli.Z i) = Pauli.toMatrix (Pauli.Z i) * ccz a b c := by
  ext t s
  rw [ccz, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

/-- `CCZ` on `a, b, c` commutes with `X i` on any qubit `i ∉ {a, b, c}`. -/
theorem ccz_mul_toMatrix_X_of_ne {a b c i : ι} (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) :
    ccz a b c * Pauli.toMatrix (Pauli.X i) = Pauli.toMatrix (Pauli.X i) * ccz a b c := by
  ext t s
  rw [ccz, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp [Pi.single_eq_of_ne ha.symm, Pi.single_eq_of_ne hb.symm, Pi.single_eq_of_ne hc.symm]
  · simp

/-- Conjugation of `X a` by `CCZ a b c` (for `a ≠ b`, `a ≠ c`) produces `X a * CZ b c`. -/
theorem ccz_mul_toMatrix_X {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) :
    ccz a b c * Pauli.toMatrix (Pauli.X a) =
      (Pauli.toMatrix (Pauli.X a) * cz b c) * ccz a b c := by
  ext t s
  rw [Matrix.mul_assoc, ccz, cz, Matrix.diagonal_mul, Matrix.diagonal_mul_diagonal,
    Matrix.mul_diagonal, toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp only [mul_one, one_mul, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac.symm, add_zero]
    rcases F2.eq_zero_or_eq_one (s a) with ha | ha <;> rw [ha]
    · simp [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
    · simp only [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl, zero_mul, one_mul, pow_zero]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  · simp

/-- The controlled-controlled-`Z` gate on three pairwise distinct qubits belongs to the third level
`C_3` of the Clifford hierarchy (Gottesman, Section 13.2). -/
theorem ccz_mem_hierarchy_three {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⟨ccz a b c, ccz_mem_unitaryGroup a b c⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  let G : Matrix.unitaryGroup (ι → F2) ℂ := ⟨ccz a b c, ccz_mem_unitaryGroup a b c⟩
  have hX_helper : ∀ {x y z : ι} (_ : x ≠ y) (_ : x ≠ z) (hyz : y ≠ z),
      ccz a b c = ccz x y z → G * Pauli.toUnitary (Pauli.X x) * G⁻¹ ∈ Clifford ι := by
    intro x y z hxy hxz hyz heq
    let CZ : Matrix.unitaryGroup (ι → F2) ℂ := ⟨cz y z, cz_mem_unitaryGroup y z⟩
    have hconj : G * Pauli.toUnitary (Pauli.X x) * G⁻¹ = Pauli.toUnitary (Pauli.X x) * CZ := by
      apply Subtype.ext
      rw [coe_conj_toUnitary]
      change ccz a b c * Pauli.toMatrix (Pauli.X x) * (ccz a b c)ᴴ =
        Pauli.toMatrix (Pauli.X x) * cz y z
      rw [heq, ccz_mul_toMatrix_X hxy hxz, Matrix.mul_assoc, ccz_conjTranspose, ccz_mul_self,
        Matrix.mul_one]
    rw [hconj]
    exact mul_mem (ofPauli (Pauli.X x)).property (cz_mem_clifford hyz)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hia : i = a
    · subst hia
      exact hX_helper hab hac hbc rfl
    · by_cases hib : i = b
      · subst hib
        exact hX_helper hab.symm hbc hac (ccz_comm_left a i c)
      · by_cases hic : i = c
        · subst hic
          exact hX_helper hac.symm hbc.symm hab
            ((ccz_comm_right a b i).trans (ccz_comm_left a i b))
        · have hconj : G * Pauli.toUnitary (Pauli.X i) * G⁻¹ = Pauli.toUnitary (Pauli.X i) := by
            apply Subtype.ext
            rw [coe_conj_toUnitary]
            change ccz a b c * Pauli.toMatrix (Pauli.X i) * (ccz a b c)ᴴ =
              Pauli.toMatrix (Pauli.X i)
            rw [ccz_mul_toMatrix_X_of_ne hia hib hic, Matrix.mul_assoc, ccz_conjTranspose,
              ccz_mul_self, Matrix.mul_one]
          rw [hconj]
          exact (ofPauli (Pauli.X i)).property
  · have hconj : G * Pauli.toUnitary (Pauli.Z i) * G⁻¹ = Pauli.toUnitary (Pauli.Z i) := by
      apply Subtype.ext
      rw [coe_conj_toUnitary]
      change ccz a b c * Pauli.toMatrix (Pauli.Z i) * (ccz a b c)ᴴ = Pauli.toMatrix (Pauli.Z i)
      rw [ccz_mul_toMatrix_Z a b c i, Matrix.mul_assoc, ccz_conjTranspose, ccz_mul_self,
        Matrix.mul_one]
    rw [hconj]
    exact (ofPauli (Pauli.Z i)).property

/-- The controlled-controlled-`Z` gate on three pairwise distinct qubits is not in the Clifford
group (`CCZ ∈ C_3 \ C_2`). -/
theorem ccz_notMem_clifford {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⟨ccz a b c, ccz_mem_unitaryGroup a b c⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι := by
  intro hC
  let G : Matrix.unitaryGroup (ι → F2) ℂ := ⟨ccz a b c, ccz_mem_unitaryGroup a b c⟩
  let CZ : Matrix.unitaryGroup (ι → F2) ℂ := ⟨cz b c, cz_mem_unitaryGroup b c⟩
  have h1 : G * Pauli.toUnitary (Pauli.X a) * G⁻¹ ∈ hierarchy ι 1 :=
    (mem_hierarchy_two_iff.mpr hC) (Pauli.X a)
  have hconj : G * Pauli.toUnitary (Pauli.X a) * G⁻¹ = Pauli.toUnitary (Pauli.X a) * CZ := by
    apply Subtype.ext
    rw [coe_conj_toUnitary]
    change ccz a b c * Pauli.toMatrix (Pauli.X a) * (ccz a b c)ᴴ =
      Pauli.toMatrix (Pauli.X a) * cz b c
    rw [ccz_mul_toMatrix_X hab hac, Matrix.mul_assoc, ccz_conjTranspose, ccz_mul_self,
      Matrix.mul_one]
  rw [hconj] at h1
  have hCZ : CZ ∈ hierarchy ι 1 := by
    have hmul := mul_mem_hierarchy_one (toUnitary_mem_hierarchy_one (Pauli.X a)) h1
    have hX2 : Pauli.toUnitary (Pauli.X a) * Pauli.toUnitary (Pauli.X a) = 1 := by
      rw [← map_mul, Pauli.X_mul_X, map_one]
    rwa [← mul_assoc, hX2, one_mul] at hmul
  exact cz_notMem_hierarchy_one hbc hCZ

/-! ### Strict inclusions between the first levels -/

/-- On at least one qubit, `C_0 ⊊ C_1`. -/
theorem hierarchy_zero_ssubset_one [Nonempty ι] : hierarchy ι 0 ⊂ hierarchy ι 1 := by
  refine Set.ssubset_iff_exists.mpr ⟨hierarchy_subset_succ 0, ?_⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨Pauli.toUnitary (Pauli.X j), toUnitary_mem_hierarchy_one (Pauli.X j), ?_⟩
  intro h0
  have hcomm := commute_of_mem_hierarchy_zero h0 (Pauli.toUnitary (Pauli.Z j))
  have hP : (Pauli.X j * Pauli.Z j : Pauli ι) = Pauli.Z j * Pauli.X j :=
    Pauli.toUnitary_injective (by simpa [map_mul] using hcomm)
  rw [Pauli.X_mul_Z] at hP
  exact GenPauli.neg_ne_self _ hP

/-- On at least one qubit, `C_1 ⊊ C_2`. -/
theorem hierarchy_one_ssubset_two [Nonempty ι] : hierarchy ι 1 ⊂ hierarchy ι 2 := by
  refine Set.ssubset_iff_exists.mpr ⟨hierarchy_subset_succ 1, ?_⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩,
    mem_hierarchy_two_iff.mpr (phaseGate_mem_clifford j),
    phaseGate_notMem_hierarchy_one j⟩

/-- On at least one qubit, `C_2 ⊊ C_3`. -/
theorem hierarchy_two_ssubset_three [Nonempty ι] : hierarchy ι 2 ⊂ hierarchy ι 3 := by
  refine Set.ssubset_iff_exists.mpr ⟨hierarchy_subset_succ 2, ?_⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨⟨tGate j, tGate_mem_unitaryGroup j⟩,
    tGate_mem_hierarchy_three j,
    fun h => tGate_notMem_clifford j (mem_hierarchy_two_iff.mp h)⟩

end Clifford
