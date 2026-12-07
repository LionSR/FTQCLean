/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Binary.F2
import FTQCSkel.Pauli.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The Pauli group on qubits

`Pauli ι` is the Pauli group on the qubits `ι`: the instance of `GenPauli` with coefficients in
`F2 = ZMod 2`, phases `i^k` with `k : ZMod 4`, and `Z X = -X Z`. An element with fields `x`, `z`,
`phase` stands for `i^phase X^x Z^z`, and

`(x, z, k) * (x', z', k') = (x + x', z + z', k + k' + 2 (z ⬝ᵥ x'))`.

The operator `Y` at a site is `i X Z`. Everything that holds for all Pauli groups is stated for
`GenPauli` in `FTQCSkel.Pauli.Basic` and applies to `Pauli ι` as it stands; this file adds what is
special to qubits: negation, `Y`, the single-qubit relations, squares and orders, and the form of
Proposition 3.14 in which two Pauli operators either commute or anticommute.

Source: Gottesman, Section 3.1 (Definitions 3.1, 3.2, eqs. (3.2)-(3.4)), Section 3.4.3
(Definition 3.11, Proposition 3.14).

## Main definitions

* `Pauli ι`: the Pauli group on the qubits `ι`.
* negation on Pauli groups with phases in `ZMod 4`: multiplication by `i^2`.
* `Pauli.Y`: the operator `Y = i X Z` at one site.

## Main statements

* `Pauli.commute_iff`, `Pauli.mul_eq_neg_mul_iff`, `Pauli.commute_or_mul_eq_neg_mul`:
  Proposition 3.14.
* `Pauli.X_mul_Y`, `Pauli.Y_mul_Z`, `Pauli.Z_mul_X` and the squares: eqs. (3.2)-(3.4).
* `Pauli.pow_four`, `Pauli.mul_self_eq_one_or`: every element has order dividing four and
  squares to `1` or `-1`.
* `Pauli.card`: the group has `4 ^ (n + 1)` elements.
-/

open Matrix

/-- The Pauli group on the qubits `ι`: elements `i^phase X^x Z^z` with `x z : ι → F2` and
`phase : ZMod 4` (Gottesman, Definitions 3.1 and 3.2, p. 45). -/
abbrev Pauli (ι : Type*) : Type _ := GenPauli ι F2.toPhase

namespace GenPauli

/-! ### Negation for phases in `ZMod 4` -/

variable {ι K : Type*} [CommRing K] {φ : K →+ ZMod 4}

/-- Negation multiplies by `i^2 = -1`. -/
instance : Neg (GenPauli ι φ) := ⟨fun P => ⟨P.x, P.z, P.phase + 2⟩⟩

@[simp] theorem neg_x (P : GenPauli ι φ) : (-P).x = P.x := rfl

@[simp] theorem neg_z (P : GenPauli ι φ) : (-P).z = P.z := rfl

@[simp] theorem neg_phase (P : GenPauli ι φ) : (-P).phase = P.phase + 2 := rfl

@[simp] theorem toSymp_neg (P : GenPauli ι φ) : (-P).toSymp = P.toSymp := rfl

theorem neg_ne_self (P : GenPauli ι φ) : -P ≠ P := fun h => by
  have h2 : P.phase + 2 = P.phase := congrArg phase h
  exact absurd (add_eq_left.1 h2) (by decide)

theorem neg_one_ne_one : (-1 : GenPauli ι φ) ≠ 1 := neg_ne_self 1

theorem neg_one_eq_scalar : (-1 : GenPauli ι φ) = scalar 2 :=
  GenPauli.ext rfl rfl (zero_add 2)

variable [Fintype ι]

instance : HasDistribNeg (GenPauli ι φ) where
  neg_neg P := by
    ext1
    · rfl
    · rfl
    · change P.phase + 2 + 2 = P.phase
      rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  neg_mul P Q := by
    ext1
    · rfl
    · rfl
    · simp only [neg_phase, mul_phase, neg_z]; abel
  mul_neg P Q := by
    ext1
    · rfl
    · rfl
    · simp only [neg_phase, mul_phase, neg_x]; abel

theorem neg_eq_scalar_mul (P : GenPauli ι φ) : -P = scalar 2 * P := by
  rw [scalar_mul_eq]
  ext1
  · rfl
  · rfl
  · exact add_comm _ _

end GenPauli

namespace Pauli

export GenPauli (scalar ofX ofZ X Z ofSymp)

variable {ι : Type*}

/-- Every element of `F2` is its own negative, so inversion does not change the `x` part. -/
theorem inv_x [Fintype ι] (P : Pauli ι) : P⁻¹.x = P.x := by
  rw [GenPauli.inv_x]; funext j; exact F2.neg_eq _

theorem inv_z [Fintype ι] (P : Pauli ι) : P⁻¹.z = P.z := by
  rw [GenPauli.inv_z]; funext j; exact F2.neg_eq _

/-! ### The operator `Y` -/

section Y

variable [DecidableEq ι]

/-- The operator `Y = i X Z` on the qubit `j` (Gottesman, eq. (3.1), p. 44). -/
def Y (j : ι) : Pauli ι := ⟨Pi.single j 1, Pi.single j 1, 1⟩

@[simp] theorem Y_x (j : ι) : (Y j).x = Pi.single j 1 := rfl

@[simp] theorem Y_z (j : ι) : (Y j).z = Pi.single j 1 := rfl

@[simp] theorem Y_phase (j : ι) : (Y j).phase = 1 := rfl

variable [Fintype ι]

/-- `Y = i X Z`. -/
theorem Y_eq (j : ι) : Y j = scalar 1 * X j * Z j := by
  ext1 <;> simp

/-- `X² = 1` (Gottesman, eq. (3.2), p. 45). -/
@[simp] theorem X_mul_X (j : ι) : (X j * X j : Pauli ι) = 1 := by
  ext1 <;> simp [F2.vec_add_self]

/-- `Z² = 1` (Gottesman, eq. (3.2), p. 45). -/
@[simp] theorem Z_mul_Z (j : ι) : (Z j * Z j : Pauli ι) = 1 := by
  ext1 <;> simp [F2.vec_add_self]

/-- `Y² = 1` (Gottesman, eq. (3.2), p. 45). -/
@[simp] theorem Y_mul_Y (j : ι) : Y j * Y j = 1 := by
  ext1
  · simp [F2.vec_add_self]
  · simp [F2.vec_add_self]
  · simp only [GenPauli.mul_phase, Y_phase, Y_z, Y_x, dotProduct_single, Pi.single_eq_same,
      mul_one, F2.toPhase_one, GenPauli.one_phase]
    decide

/-- `X Y = i Z` (Gottesman, eq. (3.3), p. 45). -/
theorem X_mul_Y (j : ι) : X j * Y j = scalar 1 * Z j := by
  ext1 <;> simp [F2.vec_add_self]

/-- `Y Z = i X` (Gottesman, eq. (3.3), p. 45). -/
theorem Y_mul_Z (j : ι) : Y j * Z j = scalar 1 * X j := by
  ext1 <;> simp [F2.vec_add_self]

/-- `Z X = i Y` (Gottesman, eq. (3.3), p. 45). -/
theorem Z_mul_X (j : ι) : Z j * X j = scalar 1 * Y j := by
  ext1
  · simp
  · simp
  · simp only [GenPauli.mul_phase, GenPauli.Z_phase, GenPauli.X_phase, add_zero, GenPauli.Z_z,
      GenPauli.X_x, dotProduct_single, Pi.single_eq_same, mul_one, F2.toPhase_one, zero_add,
      GenPauli.scalar_phase, Y_phase, GenPauli.scalar_z, Y_x, Pi.zero_apply, F2.toPhase_zero]
    decide

/-- `X` and `Z` on the same qubit anticommute (Gottesman, eq. (3.4), p. 45). -/
theorem X_mul_Z (j : ι) : (X j * Z j : Pauli ι) = -(Z j * X j) := by
  ext1
  · simp [add_comm]
  · simp [add_comm]
  · simp only [GenPauli.mul_phase, GenPauli.X_phase, GenPauli.Z_phase, add_zero, GenPauli.X_z,
      GenPauli.Z_x, dotProduct_zero, F2.toPhase_zero, GenPauli.neg_phase, GenPauli.Z_z,
      GenPauli.X_x, dotProduct_single, Pi.single_eq_same, mul_one, F2.toPhase_one, zero_add]
    decide

end Y

/-! ### Commutation -/

section Commute

variable [Fintype ι]

/-- Two Pauli operators commute exactly when the symplectic form of their vectors vanishes
(Gottesman, Proposition 3.14, p. 56). -/
theorem commute_iff {P Q : Pauli ι} : Commute P Q ↔ Symp.form P.toSymp Q.toSymp = 0 :=
  GenPauli.commute_iff_of_injective F2.toPhase_injective

/-- Two Pauli operators anticommute exactly when the symplectic form of their vectors is one
(Gottesman, Proposition 3.14, p. 56). -/
theorem mul_eq_neg_mul_iff {P Q : Pauli ι} :
    P * Q = -(Q * P) ↔ Symp.form P.toSymp Q.toSymp = 1 := by
  rw [GenPauli.mul_eq_scalar_mul_mul P Q, GenPauli.neg_eq_scalar_mul, mul_left_inj,
    GenPauli.scalar_inj]
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp Q.toSymp) with h | h <;> rw [h] <;> decide

/-- Two Pauli operators either commute or anticommute (Gottesman, p. 45). -/
theorem commute_or_mul_eq_neg_mul (P Q : Pauli ι) : Commute P Q ∨ P * Q = -(Q * P) := by
  rw [commute_iff, mul_eq_neg_mul_iff]
  exact F2.eq_zero_or_eq_one _

instance [DecidableEq ι] : DecidableRel (Commute : Pauli ι → Pauli ι → Prop) := fun _ _ =>
  decidable_of_iff _ commute_iff.symm

/-! ### Squares and orders -/

/-- The square of a Pauli operator is the sign `(-1)^(k + x · z)`, where `k` is its phase. -/
theorem mul_self (P : Pauli ι) :
    P * P = scalar (P.phase + P.phase + F2.toPhase (P.z ⬝ᵥ P.x)) := by
  ext1 <;> simp [F2.vec_add_self]

/-- Every Pauli operator squares to `1` or to `-1` (Gottesman, p. 45). -/
theorem mul_self_eq_one_or (P : Pauli ι) : P * P = 1 ∨ P * P = -1 := by
  rw [mul_self, GenPauli.neg_one_eq_scalar, ← GenPauli.scalar_zero, GenPauli.scalar_inj,
    GenPauli.scalar_inj]
  generalize P.phase = k
  generalize P.z ⬝ᵥ P.x = a
  revert k a
  decide

/-- The fourth power of every Pauli operator is the identity. -/
theorem pow_four (P : Pauli ι) : P ^ 4 = 1 := by
  rw [show P ^ 4 = P * P * (P * P) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  rcases mul_self_eq_one_or P with h | h <;> rw [h]
  · exact one_mul 1
  · rw [neg_mul_neg, one_mul]

/-- The order of a Pauli operator divides four. -/
theorem orderOf_dvd_four (P : Pauli ι) : orderOf P ∣ 4 :=
  orderOf_dvd_of_pow_eq_one (pow_four P)

/-- The center of the Pauli group is the group of phases `{±1, ±i}`. -/
theorem center_eq : Subgroup.center (Pauli ι) = (GenPauli.scalarHom ι F2.toPhase).range := by
  ext P
  rw [Subgroup.mem_center_iff, MonoidHom.mem_range]
  constructor
  · intro h
    have hP : P.toSymp = 0 := Symp.form_nondegenerate.2 _ fun w => by
      obtain ⟨Q, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) w
      exact commute_iff.1 (h Q)
    exact ⟨Multiplicative.ofAdd P.phase, (GenPauli.toSymp_eq_zero_iff.1 hP).symm⟩
  · rintro ⟨a, rfl⟩ Q
    exact (GenPauli.scalar_commute _ Q).symm

/-- The Pauli group on `n` qubits has `4 ^ (n + 1)` elements (Gottesman, p. 45). -/
theorem card [DecidableEq ι] : Fintype.card (Pauli ι) = 4 ^ (Fintype.card ι + 1) := by
  have h : (4 : ℕ) ^ Fintype.card ι = (2 ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [GenPauli.card_eq, Fintype.card_fun, ZMod.card, ZMod.card, pow_succ 4, h]

end Commute

end Pauli
