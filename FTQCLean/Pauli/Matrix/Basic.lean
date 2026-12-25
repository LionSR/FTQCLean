/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Basic
import FTQCLean.Pauli.Matrix.Weyl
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
representation is the case `χ k = i^k` (`FTQCLean.Pauli.Matrix.Qubit`), where `X`, `Y`, `Z` go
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

/-- The action on basis vectors: `ω^k X^x Z^z` sends the basis vector at `s` to
`χ k * χ (φ (z ⬝ᵥ s))` times the basis vector at `s + x` (Gottesman, eq. (3.1), p. 44, for
qubits; eq. (8.4), p. 126, for qudits). -/
theorem toMatrix_mulVec_single (χ : AddChar A ℂ) (P : GenPauli ι φ) (s : ι → K) :
    toMatrix χ P *ᵥ Pi.single s 1 = (χ P.phase * χ (φ (P.z ⬝ᵥ s))) • Pi.single (s + P.x) 1 := by
  ext t
  rw [Matrix.mulVec_single_one, Matrix.col_apply, toMatrix_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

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

/-- The values of a character of an additive group in `ℂ` are nonzero. -/
theorem addChar_ne_zero {G : Type*} [AddGroup G] (ψ : AddChar G ℂ) (a : G) : ψ a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := ψ (-a)) (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])

/-- The complex conjugate of a value of a character of a finite additive group is its value at
the opposite element. -/
theorem star_addChar {G : Type*} [AddCommGroup G] [Finite G] (ψ : AddChar G ℂ) (a : G) :
    star (ψ a) = ψ (-a) :=
  (AddChar.map_neg_eq_conj ψ a).symm

/-- An additive character sends a finite sum to the product of its values. -/
theorem addChar_map_sum {α G : Type*} [AddCommMonoid G] (χ : AddChar G ℂ) (s : Finset α)
    (f : α → G) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) :=
  map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

/-- The adjoint of the matrix of an element is the matrix of its inverse. -/
theorem conjTranspose_toMatrix [Finite A] (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    (toMatrix χ P)ᴴ = toMatrix χ P⁻¹ := by
  ext t s
  rw [Matrix.conjTranspose_apply, toMatrix_apply, toMatrix_apply, inv_x, inv_z, inv_phase]
  by_cases h : s = t + P.x
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by abel), star_mul, star_addChar, star_addChar,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [neg_dotProduct, dotProduct_add, map_add, map_neg]
    abel
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']; abel)), star_zero]

/-- The matrices of the elements of a Pauli group with finitely many phases are unitary. -/
theorem toMatrix_mem_unitaryGroup [Finite A] (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    toMatrix χ P ∈ Matrix.unitaryGroup (ι → K) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_toMatrix,
    ← map_mul, mul_inv_cancel, map_one]

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- A vector `b` of `K`-coefficients with `ψ (b ⬝ᵥ s) = 1` for every configuration `s` is zero,
when the character `ψ` of `K` is primitive. -/
theorem eq_zero_of_forall_dotProduct {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {b : ι → K}
    (h : ∀ s, ψ (b ⬝ᵥ s) = 1) : b = 0 := by
  classical
  by_contra hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  apply hψ hi
  ext a
  simpa [AddChar.mulShift_apply, dotProduct_single] using h (Pi.single i a)

/-- The matrix of an element is a multiple of the identity only if its `x` part vanishes. -/
theorem x_eq_zero_of_toMatrix_eq_smul_one (χ : AddChar A ℂ) {P : GenPauli ι φ} {c : ℂ}
    (h : toMatrix χ P = c • (1 : Matrix (ι → K) (ι → K) ℂ)) : P.x = 0 := by
  by_contra hx
  have := congrFun (congrFun h P.x) 0
  rw [toMatrix_apply, ite_eq_left (zero_add _).symm, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right hx, smul_zero] at this
  exact mul_ne_zero (addChar_ne_zero _ _) (addChar_ne_zero _ _) this

/-- The matrix of an element is a multiple of the identity only if the element is a phase, when
the character `χ ∘ φ` of `K` is primitive. -/
theorem toSymp_eq_zero_of_toMatrix_eq_smul_one (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) {P : GenPauli ι φ} {c : ℂ}
    (h : toMatrix χ P = c • (1 : Matrix (ι → K) (ι → K) ℂ)) : P.toSymp = 0 := by
  have hx := x_eq_zero_of_toMatrix_eq_smul_one χ h
  have hd : ∀ s, χ P.phase * χ (φ (P.z ⬝ᵥ s)) = c := fun s => by
    have := congrFun (congrFun h s) s
    rwa [toMatrix_apply, hx, add_zero, ite_eq_left rfl, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at this
  have hz : P.z = 0 := eq_zero_of_forall_dotProduct hψ fun s => by
    have h0 := hd 0
    rw [dotProduct_zero, map_zero, AddChar.map_zero_eq_one, mul_one] at h0
    rw [AddChar.compAddMonoidHom_apply]
    exact (mul_eq_left₀ (addChar_ne_zero χ P.phase)).mp ((hd s).trans h0.symm)
  rw [toSymp, hx, hz, Symp.mk_zero]

/-- The representation is faithful when the character of the phases is injective and the
induced character `χ ∘ φ` of `K` is primitive. -/
theorem toMatrix_injective (χ : AddChar A ℂ) (hχ : Function.Injective χ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    Function.Injective (toMatrix χ : GenPauli ι φ → Matrix (ι → K) (ι → K) ℂ) := by
  intro P Q h
  have h1 : toMatrix χ (P * Q⁻¹) = (1 : ℂ) • (1 : Matrix (ι → K) (ι → K) ℂ) := by
    rw [one_smul, map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  have hs := toSymp_eq_zero_iff.mp (toSymp_eq_zero_of_toMatrix_eq_smul_one χ hψ h1)
  have ha : (P * Q⁻¹).phase = 0 := by
    have := congrFun (congrFun h1 0) 0
    rw [hs, toMatrix_scalar, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← AddChar.map_zero_eq_one χ] at this
    exact hχ this
  rw [ha, scalar_zero] at hs
  exact mul_inv_eq_one.mp hs

/-- The matrix of an element is a multiple of the identity exactly when the element is a
phase, for a faithful representation. -/
theorem toMatrix_eq_smul_one_iff (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    {P : GenPauli ι φ} :
    (∃ c : ℂ, toMatrix χ P = c • (1 : Matrix (ι → K) (ι → K) ℂ)) ↔ P.toSymp = 0 := by
  refine ⟨fun ⟨c, h⟩ => toSymp_eq_zero_of_toMatrix_eq_smul_one χ hψ h, fun h => ?_⟩
  rw [toSymp_eq_zero_iff.mp h]
  exact ⟨_, toMatrix_scalar χ P.phase⟩

end GenPauli
