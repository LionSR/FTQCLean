/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Basic
import FTQCSkel.Pauli.Matrix.Weyl
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The matrix representation of a Pauli group

For a Pauli group `GenPauli ι φ` with `φ : K →+ A` and a character `χ : AddChar A ℂ` of the
phases, `GenPauli.toMatrix χ` is the representation on the functions on configurations
`ι → K`: the element `ω^k X^x Z^z` goes to

`χ k • (shift x * clock (s ↦ χ (φ (z ⬝ᵥ s))))`,

so that it sends the basis vector `|s⟩` to `χ k * χ (φ (z ⬝ᵥ s)) • |s + x⟩`. It is a monoid
homomorphism; this is proved once, for all Pauli groups, from the Weyl relation. The qubit
representation is the case `χ k = i^k` (`FTQCSkel.Pauli.Matrix.Qubit`), where `X`, `Y`, `Z` go
to the Pauli matrices.

The bridge theorems state what the rest of the library may use about the representation. Those
that need hypotheses name them: unitarity needs the phase group to be finite; injectivity needs
`χ` injective and the character `χ ∘ φ` of `K` primitive.

Source: Gottesman, Section 3.1 (eq. (3.1), Definitions 3.1, 3.2), Section 8.1 (eqs. (8.4),
(8.5), (8.32)-(8.35)).

## Main definitions

* `GenPauli.dotChar`: the character `s ↦ ψ (b ⬝ᵥ s)` of the configurations.
* `GenPauli.toMatrix`: the representation.

## Main statements

* `GenPauli.toMatrix_apply`: the entries.
* `GenPauli.toMatrix_mulVec_single`: the action on basis vectors.
* `GenPauli.toMatrix_mul_comm`: the commutation relation of the matrices.
* `GenPauli.conjTranspose_toMatrix`: the adjoint is the matrix of the inverse.
* `GenPauli.toMatrix_mem_unitaryGroup`: the matrices are unitary.
* `GenPauli.toMatrix_injective`: the representation is faithful.
-/

open Matrix

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] {φ : K →+ A}

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- The character `s ↦ ψ (b ⬝ᵥ s)` of the configurations `ι → K`, for a character `ψ` of `K`. -/
def dotChar (ψ : AddChar K ℂ) (b : ι → K) : AddChar (ι → K) ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.mk' (fun s => b ⬝ᵥ s) (dotProduct_add b))

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
@[simp] theorem dotChar_apply (ψ : AddChar K ℂ) (b s : ι → K) : dotChar ψ b s = ψ (b ⬝ᵥ s) :=
  rfl

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
theorem dotChar_add (ψ : AddChar K ℂ) (b b' : ι → K) :
    dotChar ψ (b + b') = dotChar ψ b * dotChar ψ b' := by
  ext s
  simp [add_dotProduct, AddChar.map_add_eq_mul]

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
@[simp] theorem dotChar_zero (ψ : AddChar K ℂ) : dotChar ψ (0 : ι → K) = 1 := by
  ext s
  simp

/-- The matrix representation of a Pauli group on the functions on configurations `ι → K`,
attached to a character `χ` of the phases: `ω^k X^x Z^z` goes to the matrix sending the basis
vector at `s` to `χ k * χ (φ (z ⬝ᵥ s))` times the basis vector at `s + x`. -/
noncomputable def toMatrix (χ : AddChar A ℂ) : GenPauli ι φ →* Matrix (ι → K) (ι → K) ℂ where
  toFun P := χ P.phase • (Weyl.shift P.x * Weyl.clock (dotChar (χ.compAddMonoidHom φ) P.z))
  map_one' := by simp
  map_mul' P Q := by
    have key : Weyl.shift P.x * Weyl.clock (dotChar (χ.compAddMonoidHom φ) P.z) *
          (Weyl.shift Q.x * Weyl.clock (dotChar (χ.compAddMonoidHom φ) Q.z)) =
        χ (φ (P.z ⬝ᵥ Q.x)) • (Weyl.shift P.x * Weyl.shift Q.x *
          (Weyl.clock (dotChar (χ.compAddMonoidHom φ) P.z) *
            Weyl.clock (dotChar (χ.compAddMonoidHom φ) Q.z))) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Weyl.clock _) (Weyl.shift Q.x),
        Weyl.clock_mul_shift, Matrix.smul_mul, Matrix.mul_smul, dotChar_apply,
        AddChar.compAddMonoidHom_apply]
      simp only [Matrix.mul_assoc]
    simp only [mul_phase, mul_x, mul_z, AddChar.map_add_eq_mul, Weyl.shift_add, dotChar_add,
      Weyl.clock_mul]
    rw [smul_mul_smul_comm, key, smul_smul]

theorem toMatrix_def (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    toMatrix χ P =
      χ P.phase • (Weyl.shift P.x * Weyl.clock (dotChar (χ.compAddMonoidHom φ) P.z)) :=
  rfl

/-- The entries of the matrix of an element of a Pauli group. -/
theorem toMatrix_apply (χ : AddChar A ℂ) (P : GenPauli ι φ) (t s : ι → K) :
    toMatrix χ P t s = if t = s + P.x then χ P.phase * χ (φ (P.z ⬝ᵥ s)) else 0 := by
  rw [toMatrix_def, Matrix.smul_apply, Weyl.shift_mul_clock_apply]
  split_ifs <;> simp

/-- A phase goes to the corresponding multiple of the identity matrix. -/
theorem toMatrix_scalar (χ : AddChar A ℂ) (a : A) :
    toMatrix χ (scalar a : GenPauli ι φ) = χ a • (1 : Matrix (ι → K) (ι → K) ℂ) := by
  simp [toMatrix_def]

-- SKEL unit=pauli.matrix size=S route=`Matrix.mulVec_single_one`, then `toMatrix_apply`
/-- The action on basis vectors: `ω^k X^x Z^z` sends the basis vector at `s` to
`χ k * χ (φ (z ⬝ᵥ s))` times the basis vector at `s + x` (Gottesman, eq. (3.1), p. 44, for
qubits; eq. (8.4), p. 126, for qudits). -/
theorem toMatrix_mulVec_single (χ : AddChar A ℂ) (P : GenPauli ι φ) (s : ι → K) :
    toMatrix χ P *ᵥ Pi.single s 1 = (χ P.phase * χ (φ (P.z ⬝ᵥ s))) • Pi.single (s + P.x) 1 := by
  sorry

/-- Exchanging the matrices of two elements costs the phase given by the symplectic form of
their vectors (Gottesman, Proposition 3.14, p. 56, and eq. (8.15), p. 127, for matrices). -/
theorem toMatrix_mul_comm (χ : AddChar A ℂ) (P Q : GenPauli ι φ) :
    toMatrix χ P * toMatrix χ Q =
      χ (φ (Symp.form P.toSymp Q.toSymp)) • (toMatrix χ Q * toMatrix χ P) := by
  rw [← map_mul, mul_eq_scalar_mul_mul, map_mul, toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, map_mul]

/-- The matrices of commuting elements commute. -/
theorem toMatrix_commute (χ : AddChar A ℂ) {P Q : GenPauli ι φ} (h : Commute P Q) :
    Commute (toMatrix χ P) (toMatrix χ Q) :=
  h.map (toMatrix χ)

-- SKEL unit=pauli.matrix size=M route=adjoints of shift and clock, then the Weyl relation
/-- The adjoint of the matrix of an element is the matrix of its inverse. -/
theorem conjTranspose_toMatrix [Finite A] (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    (toMatrix χ P)ᴴ = toMatrix χ P⁻¹ := by
  sorry

-- SKEL unit=pauli.matrix size=S route=`conjTranspose_toMatrix` and `map_mul`
/-- The matrices of the elements of a Pauli group with finitely many phases are unitary. -/
theorem toMatrix_mem_unitaryGroup [Finite A] (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    toMatrix χ P ∈ Matrix.unitaryGroup (ι → K) ℂ := by
  sorry

-- SKEL unit=pauli.matrix size=M route=compare entries; primitivity gives `z = 0`
/-- The representation is faithful when the character of the phases is injective and the
induced character `χ ∘ φ` of `K` is primitive. -/
theorem toMatrix_injective (χ : AddChar A ℂ) (hχ : Function.Injective χ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    Function.Injective (toMatrix χ : GenPauli ι φ → Matrix (ι → K) (ι → K) ℂ) := by
  sorry

-- SKEL unit=pauli.matrix size=S route=entries: a scalar matrix forces `x = 0`, then `z = 0`
/-- The matrix of an element is a multiple of the identity exactly when the element is a
phase, for a faithful representation. -/
theorem toMatrix_eq_smul_one_iff (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    {P : GenPauli ι φ} :
    (∃ c : ℂ, toMatrix χ P = c • (1 : Matrix (ι → K) (ι → K) ℂ)) ↔ P.toSymp = 0 := by
  sorry

end GenPauli
