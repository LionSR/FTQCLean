/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Cayley transform of skew-symmetric matrices

For a real skew-symmetric matrix `S` (`Sᵀ = -S`):

* `det_one_add_ne_zero`: `1 + S` is invertible, since `vᵀ (1 + S) v = ‖v‖²`
  (`dot_mulVec_self`).
* `transpose_mul_cayley`, `det_cayley`, `cayley_mem_specialOrthogonalGroup`: the
  **Cayley transform** `Q = (1 - S)(1 + S)⁻¹` is orthogonal with `det Q = 1`, because `1 ± S`
  commute and `(1 + S)ᵀ = 1 - S`.
* `cayley_cayley`: the transform is an involution, `S = (1 - Q)(1 + Q)⁻¹`.

This rational parametrisation of `SO(n)` (away from rotations with eigenvalue `-1`) is used in
structure-preserving integrators and orthogonally constrained optimisation. The unitary
version appears in `FTQCLean.FT.SolovayKitaev.SpecialUnitary`.

## References

* A. Cayley, *Sur quelques propriétés des déterminants gauches*, J. Reine Angew. Math. 32
  (1846).
* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., §IV.8.3.
-/

open Matrix

namespace CayleyTransform

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}

omit [DecidableEq n] in
/-- For skew-symmetric `S`, `vᵀ S v = 0`. -/
theorem dot_mulVec_self (hS : Sᵀ = -S) (v : n → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (Sᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hS, neg_mulVec, dotProduct_neg] at h
  linarith

/-- `1 + S` is invertible for skew-symmetric `S`: `vᵀ (1 + S) v = ‖v‖²`. -/
theorem det_one_add_ne_zero (hS : Sᵀ = -S) : (1 + S).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  have : v ⬝ᵥ ((1 + S) *ᵥ v) = v ⬝ᵥ v := by
    rw [add_mulVec, one_mulVec, dotProduct_add, dot_mulVec_self hS, add_zero]
  rw [hv0, dotProduct_zero] at this
  exact hv (dotProduct_self_eq_zero.1 this.symm)

omit [Fintype n] in
theorem transpose_one_add (hS : Sᵀ = -S) : (1 + S)ᵀ = 1 - S := by
  rw [transpose_add, transpose_one, hS, sub_eq_add_neg]

omit [Fintype n] in
theorem transpose_one_sub (hS : Sᵀ = -S) : (1 - S)ᵀ = 1 + S := by
  rw [transpose_sub, transpose_one, hS, sub_neg_eq_add]

theorem det_one_sub_ne_zero (hS : Sᵀ = -S) : (1 - S).det ≠ 0 := by
  rw [← transpose_one_add hS, det_transpose]; exact det_one_add_ne_zero hS

/-- The **Cayley transform** `Q = (1 - S)(1 + S)⁻¹`. -/
noncomputable def cayley (S : Matrix n n ℝ) : Matrix n n ℝ := (1 - S) * (1 + S)⁻¹

/-- The Cayley transform of a skew-symmetric matrix is orthogonal. -/
theorem transpose_mul_cayley (hS : Sᵀ = -S) : (cayley S)ᵀ * cayley S = 1 := by
  have h1 : IsUnit (1 + S).det := (det_one_add_ne_zero hS).isUnit
  have h2 : IsUnit (1 - S).det := (det_one_sub_ne_zero hS).isUnit
  have hc : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by
    noncomm_ring
  rw [cayley, transpose_mul, transpose_nonsing_inv, transpose_one_add hS, transpose_one_sub hS]
  calc (1 - S)⁻¹ * (1 + S) * ((1 - S) * (1 + S)⁻¹)
      = (1 - S)⁻¹ * ((1 + S) * (1 - S)) * (1 + S)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 - S)⁻¹ * (1 - S) * ((1 + S) * (1 + S)⁻¹) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ h2, mul_nonsing_inv _ h1, Matrix.one_mul]

/-- The Cayley transform of a skew-symmetric matrix has determinant `1`. -/
theorem det_cayley (hS : Sᵀ = -S) : (cayley S).det = 1 := by
  rw [cayley, det_mul, det_nonsing_inv, ← transpose_one_add hS, det_transpose,
    Ring.inverse_eq_inv', mul_inv_cancel₀ (det_one_add_ne_zero hS)]

/-- So `S ↦ (1 - S)(1 + S)⁻¹` maps skew-symmetric matrices into `SO(n)`. -/
theorem cayley_mem_specialOrthogonalGroup (hS : Sᵀ = -S) :
    cayley S ∈ specialOrthogonalGroup n ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  exact ⟨transpose_mul_cayley hS, det_cayley hS⟩

/-- **The Cayley transform is an involution**: `S = (1 - Q)(1 + Q)⁻¹` for `Q = cayley S`. -/
theorem cayley_cayley (hS : Sᵀ = -S) : cayley (cayley S) = S := by
  have h1 : IsUnit (1 + S).det := (det_one_add_ne_zero hS).isUnit
  have hQ1 : 1 + cayley S = (2 : ℝ) • (1 + S)⁻¹ := by
    have : 1 = (1 + S) * (1 + S)⁻¹ := (mul_nonsing_inv _ h1).symm
    rw [cayley]
    nth_rewrite 1 [this]
    rw [← Matrix.add_mul, two_smul, show (1 + S + (1 - S) : Matrix n n ℝ) = 1 + 1 by abel,
      Matrix.add_mul, Matrix.one_mul]
  have hQ2 : 1 - cayley S = S * (1 + cayley S) := by
    have : 1 = (1 + S) * (1 + S)⁻¹ := (mul_nonsing_inv _ h1).symm
    rw [hQ1, cayley, Matrix.mul_smul]
    nth_rewrite 1 [this]
    rw [← Matrix.sub_mul, two_smul, show (1 + S - (1 - S) : Matrix n n ℝ) = S + S by abel,
      Matrix.add_mul]
  have hQu : IsUnit (1 + cayley S).det := by
    rw [hQ1, det_smul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact (mul_ne_zero (pow_ne_zero _ two_ne_zero) (inv_ne_zero h1.ne_zero)).isUnit
  rw [show cayley (cayley S) = (1 - cayley S) * (1 + cayley S)⁻¹ from rfl, hQ2,
    Matrix.mul_assoc, mul_nonsing_inv _ hQu, Matrix.mul_one]

end CayleyTransform
