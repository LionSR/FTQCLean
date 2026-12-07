/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Shift and clock matrices of a finite abelian group

For a finite abelian group `G`, written additively, the *shift* by `a : G` is the permutation
matrix sending the basis vector `|s⟩` to `|s + a⟩`, and the *clock* of an additive character
`χ : AddChar G ℂ` is the diagonal matrix with entries `χ s`. They satisfy the Weyl relation

`clock χ * shift a = χ a • (shift a * clock χ)`.

With `G` the configurations `ι → K` of a register, the shifts are the operators `X^a` and the
clocks of the characters `s ↦ ψ (b ⬝ᵥ s)` are the operators `Z^b`; the matrix representation of
every Pauli group is built from them in `FTQCLean.Pauli.Matrix.Basic`.

Source: Gottesman, Section 3.1 (eq. (3.1)), Section 8.1 (eqs. (8.4), (8.5), (8.32)-(8.35)).

## Main definitions

* `Weyl.shift`, `Weyl.clock`.

## Main statements

* `Weyl.shift_add`, `Weyl.clock_mul`: both are multiplicative.
* `Weyl.clock_mul_shift`: the Weyl relation.
* `Weyl.conjTranspose_shift`, `Weyl.conjTranspose_clock`: the adjoints.
-/

open Matrix

namespace Weyl

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The shift by `a`: the permutation matrix sending the basis vector at `s` to the basis vector
at `s + a`. -/
def shift (a : G) : Matrix G G ℂ := Matrix.of fun t s => if t = s + a then 1 else 0

/-- The clock of an additive character: the diagonal matrix with entries `χ s`. -/
def clock (χ : AddChar G ℂ) : Matrix G G ℂ := Matrix.diagonal χ

omit [Fintype G] in
theorem shift_apply (a t s : G) : shift a t s = if t = s + a then 1 else 0 := rfl

omit [Fintype G] in
theorem clock_apply (χ : AddChar G ℂ) (t s : G) :
    clock χ t s = if t = s then χ t else 0 :=
  Matrix.diagonal_apply _ _ _

omit [Fintype G] in
@[simp] theorem shift_zero : shift (0 : G) = 1 := by
  ext t s
  simp [shift, Matrix.one_apply]

/-- Shifts compose by adding the displacements. -/
theorem shift_add (a b : G) : shift (a + b) = shift a * shift b := by
  ext t s
  simp only [shift, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (s + b)]
  · simp [add_assoc, add_comm b a]
  · intro u _ hu; simp [hu]
  · intro hu; exact absurd (Finset.mem_univ _) hu

omit [Fintype G] in
@[simp] theorem clock_one : clock (1 : AddChar G ℂ) = 1 := by
  ext t s
  simp [clock, Matrix.diagonal_apply, Matrix.one_apply]

/-- Clocks compose by multiplying the characters. -/
theorem clock_mul (χ χ' : AddChar G ℂ) : clock (χ * χ') = clock χ * clock χ' := by
  rw [clock, clock, clock, Matrix.diagonal_mul_diagonal]
  rfl

/-- The Weyl relation: moving a clock past a shift costs the value of the character at the
displacement (Gottesman, eq. (8.5), p. 126). -/
theorem clock_mul_shift (χ : AddChar G ℂ) (a : G) :
    clock χ * shift a = χ a • (shift a * clock χ) := by
  ext t s
  simp only [clock, shift, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [AddChar.map_add_eq_mul]
    ring
  · simp

/-- The entries of a shift followed by nothing and preceded by a clock: the operator
`shift a * clock χ` sends the basis vector at `s` to `χ s` times the basis vector at `s + a`. -/
theorem shift_mul_clock_apply (a : G) (χ : AddChar G ℂ) (t s : G) :
    (shift a * clock χ) t s = if t = s + a then χ s else 0 := by
  simp only [clock, shift, Matrix.mul_diagonal, Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype G] in
/-- The adjoint of a shift is the shift by the opposite displacement. -/
theorem conjTranspose_shift (a : G) : (shift a)ᴴ = shift (-a) := by
  ext t s
  simp only [Matrix.conjTranspose_apply, shift_apply]
  have h : s = t + a ↔ t = s + -a := by
    constructor <;> rintro rfl <;> abel
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact (h2 (h.1 h1)).elim
  · exact (h1 (h.2 h2)).elim
  · exact star_zero ℂ

omit [Fintype G] in
/-- The adjoint of the clock of a character of a finite group is the clock of the inverse
character. -/
theorem conjTranspose_clock [Finite G] (χ : AddChar G ℂ) : (clock χ)ᴴ = clock χ⁻¹ := by
  rw [clock, clock, Matrix.diagonal_conjTranspose]
  congr 1
  ext s
  rw [Pi.star_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]
  rfl

end Weyl
