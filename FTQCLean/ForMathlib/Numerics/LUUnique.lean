/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniqueness of the LU factorisation

An *LU factorisation* writes `A = L U` with `L` unit lower triangular (`IsUnitLower`) and `U`
upper triangular; Gaussian elimination without pivoting computes it.

* `det_LU`: `det (L U) = ∏ U_ii`, the product of the pivots.
* `lu_unique`: for invertible `A` the factorisation is unique. If `L₁ U₁ = L₂ U₂` then
  `X = L₂⁻¹ L₁ = U₂ U₁⁻¹` is both lower and upper triangular (triangularity survives products
  and inverses), so diagonal, and its diagonal is `1` because `L₁ = L₂ X` has unit diagonal.

## References

* G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., Thm. 3.2.1.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Thm. 9.1.
-/

open Matrix Finset

namespace LUUnique

variable {m K : Type*} [Fintype m] [LinearOrder m] [DecidableEq m] [Field K]

/-- `L` is unit lower triangular. -/
def IsUnitLower (L : Matrix m m K) : Prop := L.IsLowerTriangular ∧ ∀ i, L i i = 1

variable {L L₁ L₂ U U₁ U₂ : Matrix m m K}

theorem det_unitLower (hL : IsUnitLower L) : L.det = 1 := by
  rw [det_of_isLowerTriangular _ hL.1]
  simp [hL.2]

/-- In an `LU` factorisation, `det (L U) = ∏ U_ii`. -/
theorem det_LU (hL : IsUnitLower L) (hU : U.IsUpperTriangular) : (L * U).det = ∏ i, U i i := by
  rw [det_mul, det_unitLower hL, one_mul, det_of_isUpperTriangular hU]

omit [Fintype m] [DecidableEq m] in
theorem lower_upper_eq_zero {X : Matrix m m K} (hl : X.IsLowerTriangular)
    (hu : X.IsUpperTriangular) {i j : m} (hij : i ≠ j) : X i j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hl (show OrderDual.toDual j < OrderDual.toDual i from h)
  · exact hu h

/-- **Uniqueness of the LU factorisation**: if `L₁ U₁ = L₂ U₂` with `L_i` unit lower
triangular and `U_i` upper triangular, `U₁` invertible, then `L₁ = L₂` and `U₁ = U₂`. -/
theorem lu_unique (hL₁ : IsUnitLower L₁) (hL₂ : IsUnitLower L₂) (hU₁ : U₁.IsUpperTriangular)
    (hU₂ : U₂.IsUpperTriangular) (hdet : U₁.det ≠ 0) (h : L₁ * U₁ = L₂ * U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  have hL₂u : IsUnit L₂.det := by rw [det_unitLower hL₂]; exact isUnit_one
  have hL₁u : IsUnit L₁.det := by rw [det_unitLower hL₁]; exact isUnit_one
  have hU₁u : IsUnit U₁.det := hdet.isUnit
  let _ := invertibleOfIsUnitDet L₂ hL₂u
  let _ := invertibleOfIsUnitDet U₁ hU₁u
  set X := L₂⁻¹ * L₁ with hX
  have hX2 : X = U₂ * U₁⁻¹ := by
    rw [hX]
    calc L₂⁻¹ * L₁ = L₂⁻¹ * L₁ * (U₁ * U₁⁻¹) := by rw [mul_nonsing_inv _ hU₁u, Matrix.mul_one]
      _ = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U₂ * U₁⁻¹ := by rw [h, ← Matrix.mul_assoc, nonsing_inv_mul _ hL₂u, Matrix.one_mul]
  have hlow : X.IsLowerTriangular :=
    (blockTriangular_inv_of_blockTriangular hL₂.1).mul hL₁.1
  have hup : X.IsUpperTriangular := by
    rw [hX2]; exact hU₂.mul (blockTriangular_inv_of_blockTriangular hU₁)
  have hLX : L₁ = L₂ * X := by
    rw [hX, ← Matrix.mul_assoc, mul_nonsing_inv _ hL₂u, Matrix.one_mul]
  have hdiag : ∀ i, X i i = 1 := by
    intro i
    have := congrFun (congrFun hLX i) i
    rw [hL₁.2, Matrix.mul_apply, sum_eq_single i (fun k _ hk => by
      rw [lower_upper_eq_zero hlow hup hk, mul_zero]) (by simp), hL₂.2, one_mul] at this
    exact this.symm
  have hX1 : X = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hdiag, one_apply_eq]
    · rw [lower_upper_eq_zero hlow hup hij, one_apply_ne hij]
  have hL : L₁ = L₂ := by rw [hLX, hX1, Matrix.mul_one]
  refine ⟨hL, ?_⟩
  rw [← hL] at h
  calc U₁ = L₁⁻¹ * (L₁ * U₁) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hL₁u,
        Matrix.one_mul]
    _ = U₂ := by rw [h, ← Matrix.mul_assoc, nonsing_inv_mul _ hL₁u, Matrix.one_mul]

end LUUnique
