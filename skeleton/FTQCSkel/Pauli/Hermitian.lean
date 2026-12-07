/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Qubit

/-!
# Hermitian Pauli operators

In the matrix representation of a Pauli group the adjoint of an operator is its inverse, so an
operator is Hermitian exactly when it is its own inverse. This file takes that as the definition
(`GenPauli.IsHermitian`); the agreement with matrices is proved with the representation.

For qubits, each symplectic vector `v` has exactly two Hermitian operators above it, `herm v` and
`-herm v`. Here `herm v` is the tensor product of the matrices `I`, `X`, `Y`, `Z` with no further
phase; since `Y = i X Z`, its phase is `i` to the number of sites of `Y` type, counted modulo
four (`Pauli.numY`). An element of the Pauli group is Hermitian or anti-Hermitian.

Source: Gottesman, Section 3.1 (p. 45, properties of the Pauli group), Section 3.2 (the stabilizer
consists of Hermitian operators).

## Main definitions

* `GenPauli.IsHermitian`: `P⁻¹ = P`.
* `Pauli.numY`: the number of sites of `Y` type of a binary symplectic vector.
* `Pauli.herm`: the Hermitian operator without sign above a binary symplectic vector.

## Main statements

* `Pauli.isHermitian_iff_phase`: `i^k X^x Z^z` is Hermitian exactly when `2k = 2 (x · z)` modulo
  four.
* `Pauli.isHermitian_herm`, `Pauli.isHermitian_iff_eq_herm`.
* `Pauli.isHermitian_or`: every element is Hermitian or `i` times a Hermitian element.
-/

open Matrix

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A] {φ : K →+ A}

/-- An element of a Pauli group is Hermitian when it is its own inverse. -/
def IsHermitian (P : GenPauli ι φ) : Prop := P⁻¹ = P

instance [DecidableEq (ι → K)] [DecidableEq A] :
    DecidablePred (IsHermitian : GenPauli ι φ → Prop) :=
  fun P => inferInstanceAs (Decidable (P⁻¹ = P))

theorem isHermitian_iff {P : GenPauli ι φ} : P.IsHermitian ↔ P⁻¹ = P := Iff.rfl

/-- An element is Hermitian exactly when its square is the identity. -/
theorem isHermitian_iff_mul_self {P : GenPauli ι φ} : P.IsHermitian ↔ P * P = 1 :=
  mul_eq_one_iff_inv_eq.symm

theorem isHermitian_one : (1 : GenPauli ι φ).IsHermitian := inv_one

theorem IsHermitian.inv {P : GenPauli ι φ} (h : P.IsHermitian) : P⁻¹.IsHermitian := by
  rw [isHermitian_iff] at h ⊢
  rw [h, h]

/-- The product of two commuting Hermitian elements is Hermitian. -/
theorem IsHermitian.mul {P Q : GenPauli ι φ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : Commute P Q) : (P * Q).IsHermitian := by
  rw [isHermitian_iff] at hP hQ ⊢
  rw [_root_.mul_inv_rev, hP, hQ, h.eq]

end GenPauli

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- `i^k X^x Z^z` is Hermitian exactly when `2k = 2 (x · z)` modulo four. -/
theorem isHermitian_iff_phase {P : Pauli ι} :
    P.IsHermitian ↔ P.phase + P.phase = F2.toPhase (P.z ⬝ᵥ P.x) := by
  rw [GenPauli.isHermitian_iff_mul_self, mul_self, GenPauli.scalar_eq_one, add_eq_zero_iff_eq_neg,
    F2.neg_toPhase]

/-- The number of sites at which a binary symplectic vector is of `Y` type. -/
def numY (v : Symp ι F2) : ℕ :=
  (Finset.univ.filter fun i => v (Sum.inl i) = 1 ∧ v (Sum.inr i) = 1).card

/-- The Hermitian Pauli operator without sign above a binary symplectic vector: the tensor
product of the matrices `I`, `X`, `Y`, `Z` given by the vector. Its phase is `i` to the number
of sites of `Y` type, because `Y = i X Z`. -/
def herm (v : Symp ι F2) : Pauli ι := ⟨Symp.x v, Symp.z v, (numY v : ZMod 4)⟩

@[simp] theorem herm_x (v : Symp ι F2) : (herm v).x = Symp.x v := rfl

@[simp] theorem herm_z (v : Symp ι F2) : (herm v).z = Symp.z v := rfl

@[simp] theorem herm_phase (v : Symp ι F2) : (herm v).phase = (numY v : ZMod 4) := rfl

@[simp] theorem toSymp_herm (v : Symp ι F2) : (herm v).toSymp = v := Symp.mk_x_z v

-- SKEL unit=pauli.hermitian size=M route=`z ⬝ᵥ x` is `numY` mod 2; then `isHermitian_iff_phase`
/-- The operator `herm v` is Hermitian. -/
theorem isHermitian_herm (v : Symp ι F2) : (herm v).IsHermitian := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=`isHermitian_iff_phase`: `2k = 2k'` in `ZMod 4`
/-- The Hermitian elements above a symplectic vector are the two operators `± herm v`
(Gottesman, p. 45). -/
theorem isHermitian_iff_eq_herm {P : Pauli ι} :
    P.IsHermitian ↔ P = herm P.toSymp ∨ P = -herm P.toSymp := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=cases on the parity of `k + numY`
/-- Every element of the Pauli group is Hermitian or `i` times a Hermitian element, that is,
Hermitian or anti-Hermitian. -/
theorem isHermitian_or (P : Pauli ι) : P.IsHermitian ∨ (scalar 1 * P).IsHermitian := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=`isHermitian_iff_mul_self` and `mul_self_eq_one_or`
/-- An element of the Pauli group is anti-Hermitian exactly when its square is `-1`. -/
theorem not_isHermitian_iff {P : Pauli ι} : ¬ P.IsHermitian ↔ P * P = -1 := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=no site of the zero vector is of `Y` type
/-- The Hermitian representative of the zero vector is the identity. -/
theorem herm_zero : herm (0 : Symp ι F2) = 1 := by
  sorry

section Generators

variable [DecidableEq ι]

theorem isHermitian_X (j : ι) : (X j : Pauli ι).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (X_mul_X j)

theorem isHermitian_Y (j : ι) : (Y j).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (Y_mul_Y j)

theorem isHermitian_Z (j : ι) : (Z j : Pauli ι).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (Z_mul_Z j)

-- SKEL unit=pauli.hermitian size=S route=the only site of `Y` type is `j`
/-- The Hermitian representative of the vector of `Y` at a site is `Y` at that site. -/
theorem herm_toSymp_Y (j : ι) : herm (Y j).toSymp = Y j := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=no site is of `Y` type
/-- The Hermitian representative of the vector of `X` at a site is `X` at that site. -/
theorem herm_toSymp_X (j : ι) : herm (X j : Pauli ι).toSymp = X j := by
  sorry

-- SKEL unit=pauli.hermitian size=S route=no site is of `Y` type
/-- The Hermitian representative of the vector of `Z` at a site is `Z` at that site. -/
theorem herm_toSymp_Z (j : ι) : herm (Z j : Pauli ι).toSymp = Z j := by
  sorry

end Generators

end Pauli
