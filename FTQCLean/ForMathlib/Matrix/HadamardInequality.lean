/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Hadamard's determinant inequality

**Theorems.**

* `Matrix.abs_det_le_prod_norm_rows`. For a real square matrix `M`,
  `|det M| ≤ ∏ᵢ ‖Mᵢ‖`, the product of the Euclidean lengths of its rows.
* `Matrix.det_sq_le_prod`. Equivalently `(det M)² ≤ ∏ᵢ ∑ⱼ Mᵢⱼ²`.
* `Matrix.det_sq_le_pow`. If `|Mᵢⱼ| ≤ 1`, then `(det M)² ≤ nⁿ`. Hadamard matrices attain this
  bound, which is why they give optimal designs and codes.

**Proof.** Run Gram–Schmidt on the rows `fᵢ`, giving an orthonormal basis `eᵢ` such that the
change-of-basis matrix is triangular with diagonal `⟪eᵢ, fᵢ⟫`
(`OrthonormalBasis.gramSchmidtOrthonormalBasis_det`). Two orthonormal bases differ by a matrix of
determinant `±1`, so `|det M| = ∏ |⟪eᵢ, fᵢ⟫| ≤ ∏ ‖fᵢ‖` by Cauchy–Schwarz.

## References

* J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. 17
  (1893).
-/

open Finset InnerProductSpace

namespace Matrix

variable {n : ℕ}

/-- **Hadamard's inequality.** -/
theorem abs_det_le_prod_norm_rows (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))‖ := by
  set f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (M i)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  set e := gramSchmidtOrthonormalBasis h f
  set std := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet : M.det = std.toBasis.det e.toBasis * e.toBasis.det f := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix, ← Module.Basis.det_apply, Module.Basis.det_apply]
    rw [← det_transpose]
    congr 1
  have hstd : |std.toBasis.det e.toBasis| = 1 := by
    rw [OrthonormalBasis.coe_toBasis]
    rcases std.det_to_matrix_orthonormalBasis_real e with h1 | h1 <;> simp [h1]
  rw [hdet, abs_mul, hstd, one_mul, gramSchmidtOrthonormalBasis_det, abs_prod]
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  calc |inner ℝ (e i) (f i)| ≤ ‖e i‖ * ‖f i‖ := abs_real_inner_le_norm _ _
    _ = ‖f i‖ := by rw [e.orthonormal.1 i, one_mul]

/-- **Hadamard's inequality**, squared form. -/
theorem det_sq_le_prod (M : Matrix (Fin n) (Fin n) ℝ) : M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  have h := abs_det_le_prod_norm_rows M
  have h2 : |M.det| ^ 2 ≤ (∏ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, ← prod_pow] at h2
  refine h2.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun j _ => by positivity)]
  simp [sq_abs]

/-- **Hadamard's bound**: a matrix with entries in `[-1, 1]` has `(det M)² ≤ nⁿ`. -/
theorem det_sq_le_pow (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, |M i j| ≤ 1) :
    M.det ^ 2 ≤ (n : ℝ) ^ n := by
  refine (det_sq_le_prod M).trans ?_
  rw [show ((n : ℝ) ^ n) = ∏ _i : Fin n, (n : ℝ) by simp]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => sq_nonneg _) fun i _ => ?_
  calc ∑ j, M i j ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hM i j)
    _ = n := by simp

end Matrix
