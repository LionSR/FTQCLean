/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Qubit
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

/-- Unfolding of `IsHermitian`. -/
theorem isHermitian_iff {P : GenPauli ι φ} : P.IsHermitian ↔ P⁻¹ = P := Iff.rfl

/-- An element is Hermitian exactly when its square is the identity. -/
theorem isHermitian_iff_mul_self {P : GenPauli ι φ} : P.IsHermitian ↔ P * P = 1 :=
  mul_eq_one_iff_inv_eq.symm

/-- The identity is Hermitian. -/
theorem isHermitian_one : (1 : GenPauli ι φ).IsHermitian := inv_one

/-- The inverse of a Hermitian element is Hermitian. -/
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

/-- Modulo two, the number of sites of `Y` type is the dot product `z · x`. -/
theorem natCast_numY (v : Symp ι F2) : (numY v : F2) = Symp.z v ⬝ᵥ Symp.x v := by
  rw [numY, Finset.natCast_card_filter, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = v (Sum.inr i) * v (Sum.inl i)
  generalize v (Sum.inl i) = a
  generalize v (Sum.inr i) = b
  revert a b
  decide

/-- Twice a natural number in `ZMod 4` is the phase of its parity. -/
theorem natCast_add_natCast_eq_toPhase (n : ℕ) : (n : ZMod 4) + n = F2.toPhase (n : F2) := by
  rw [← nsmul_one n (A := F2), map_nsmul, F2.toPhase_one, nsmul_eq_mul, mul_two]

/-- Twice the number of sites of `Y` type is the phase of `z · x`. -/
theorem numY_add_numY (v : Symp ι F2) :
    (numY v : ZMod 4) + numY v = F2.toPhase (Symp.z v ⬝ᵥ Symp.x v) := by
  rw [natCast_add_natCast_eq_toPhase, natCast_numY]

/-- An element is Hermitian exactly when twice its phase is twice the phase of `herm` of its
vector. -/
theorem isHermitian_iff_phase_add_self {P : Pauli ι} :
    P.IsHermitian ↔ P.phase + P.phase = numY P.toSymp + numY P.toSymp := by
  rw [isHermitian_iff_phase, numY_add_numY]
  rfl

/-- An element equals `herm` of its vector exactly when its phase is that of `herm`. -/
theorem eq_herm_iff {P : Pauli ι} : P = herm P.toSymp ↔ P.phase = numY P.toSymp :=
  ⟨fun h => congrArg GenPauli.phase h, fun h => GenPauli.ext rfl rfl h⟩

/-- An element equals `-herm` of its vector exactly when its phase is that of `herm` plus
two. -/
theorem eq_neg_herm_iff {P : Pauli ι} : P = -herm P.toSymp ↔ P.phase = numY P.toSymp + 2 :=
  ⟨fun h => congrArg GenPauli.phase h, fun h => GenPauli.ext rfl rfl h⟩

/-- The operator `herm v` is Hermitian. -/
theorem isHermitian_herm (v : Symp ι F2) : (herm v).IsHermitian := by
  rw [isHermitian_iff_phase_add_self, toSymp_herm, herm_phase]

/-- The Hermitian elements above a symplectic vector are the two operators `± herm v`
(Gottesman, p. 45). -/
theorem isHermitian_iff_eq_herm {P : Pauli ι} :
    P.IsHermitian ↔ P = herm P.toSymp ∨ P = -herm P.toSymp := by
  rw [isHermitian_iff_phase_add_self, eq_herm_iff, eq_neg_herm_iff]
  generalize P.phase = k
  generalize (numY P.toSymp : ZMod 4) = m
  revert k m
  decide

/-- Every Pauli operator is a phase times the Hermitian operator above its vector. -/
theorem eq_scalar_mul_herm (P : Pauli ι) :
    P = scalar (P.phase - (numY P.toSymp : ZMod 4)) * herm P.toSymp := by
  rw [GenPauli.scalar_mul_eq]
  exact GenPauli.ext rfl rfl (by simp)

/-- Every element of the Pauli group is Hermitian or `i` times a Hermitian element, that is,
Hermitian or anti-Hermitian. -/
theorem isHermitian_or (P : Pauli ι) : P.IsHermitian ∨ (scalar 1 * P).IsHermitian := by
  rw [isHermitian_iff_phase_add_self, isHermitian_iff_phase_add_self, GenPauli.toSymp_mul,
    GenPauli.toSymp_scalar, zero_add, GenPauli.mul_phase, GenPauli.scalar_phase,
    GenPauli.scalar_z, zero_dotProduct, map_zero, add_zero]
  generalize P.phase = k
  generalize (numY P.toSymp : ZMod 4) = m
  revert k m
  decide

/-- An element of the Pauli group is anti-Hermitian exactly when its square is `-1`. -/
theorem not_isHermitian_iff {P : Pauli ι} : ¬ P.IsHermitian ↔ P * P = -1 := by
  rw [GenPauli.isHermitian_iff_mul_self]
  refine ⟨(mul_self_eq_one_or P).resolve_left, fun h h1 => ?_⟩
  exact GenPauli.neg_one_ne_one (ι := ι) (φ := F2.toPhase) (h ▸ h1)

/-- The Hermitian representative of the zero vector is the identity. -/
theorem herm_zero : herm (0 : Symp ι F2) = 1 :=
  GenPauli.ext (map_zero _) (map_zero _) (by simp [numY])

section Generators

variable [DecidableEq ι]

/-- The operator `X` at a site is Hermitian. -/
theorem isHermitian_X (j : ι) : (X j : Pauli ι).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (X_mul_X j)

/-- The operator `Y` at a site is Hermitian. -/
theorem isHermitian_Y (j : ι) : (Y j).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (Y_mul_Y j)

/-- The operator `Z` at a site is Hermitian. -/
theorem isHermitian_Z (j : ι) : (Z j : Pauli ι).IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (Z_mul_Z j)

/-- The operator `Z_i Z_j`. -/
def ZZ (i j : ι) : Pauli ι := Z i * Z j

theorem isHermitian_ZZ (i j : ι) : (ZZ i j).IsHermitian :=
  (isHermitian_Z i).mul (isHermitian_Z j) (commute_iff.2 (by
    rw [Symp.form_eq_add]
    simp))

/-- The Hermitian representative of the vector of `Y` at a site is `Y` at that site. -/
theorem herm_toSymp_Y (j : ι) : herm (Y j).toSymp = Y j :=
  Eq.symm <| (eq_herm_iff (P := Y j)).2 <| by
    simp [numY, GenPauli.toSymp, Symp.mk, Pi.single_apply, Finset.filter_eq']

/-- The Hermitian representative of the vector of `X` at a site is `X` at that site. -/
theorem herm_toSymp_X (j : ι) : herm (X j : Pauli ι).toSymp = X j :=
  Eq.symm <| (eq_herm_iff (P := X j)).2 <| by simp [numY, GenPauli.toSymp, Symp.mk]

/-- The Hermitian representative of the vector of `Z` at a site is `Z` at that site. -/
theorem herm_toSymp_Z (j : ι) : herm (Z j : Pauli ι).toSymp = Z j :=
  Eq.symm <| (eq_herm_iff (P := Z j)).2 <| by simp [numY, GenPauli.toSymp, Symp.mk]

end Generators

end Pauli
