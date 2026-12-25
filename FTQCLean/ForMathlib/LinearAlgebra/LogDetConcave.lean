/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetSuperadditive
import Mathlib.Analysis.MeanInequalities

/-!
# Log-concavity of the determinant

For positive semidefinite real matrices `A, B` and `t ∈ [0, 1]`,
`det A ^ t * det B ^ (1 - t) ≤ det (t • A + (1 - t) • B)`,
i.e. `log det` is concave on the positive definite cone (Ky Fan's inequality).

* `rpow_le_det_convex_one` : `det Q ^ (1 - t) ≤ det (t • 1 + (1 - t) • Q)` for `Q ⪰ 0`,
  by the weighted AM–GM inequality `λ ^ (1 - t) ≤ t + (1 - t) λ` on each eigenvalue;
* `det_rpow_mul_le` : the general statement, reduced to `A = 1` by
  `DetSuperadditive.exists_posSemidef_det_smul_add`.
-/

open Matrix Finset Real DetSuperadditive

namespace LogDetConcave

/-- The case `A = 1`: `det Q ^ (1 - t) ≤ det (t • 1 + (1 - t) • Q)`. -/
theorem rpow_le_det_convex_one {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Q.det ^ (1 - t) ≤ (t • (1 : Matrix n n ℝ) + (1 - t) • Q).det := by
  rw [det_smul_one_add_smul hQ.isHermitian, hQ.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← finsetProd_rpow _ _ (fun i _ => hQ.eigenvalues_nonneg i)]
  refine prod_le_prod₀ (fun i _ => rpow_nonneg (hQ.eigenvalues_nonneg i) _) fun i _ => ?_
  have := geom_mean_le_arith_mean2_weighted ht0 (by linarith : 0 ≤ 1 - t) zero_le_one
    (hQ.eigenvalues_nonneg i) (by ring : t + (1 - t) = 1)
  rwa [one_rpow, one_mul, mul_one] at this

/-- Log-concavity when `A` is positive definite. -/
theorem det_rpow_mul_le_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.det ^ t * B.det ^ (1 - t) ≤ (t • A + (1 - t) • B).det := by
  obtain ⟨Q, hQ, hdetB, -, hdet⟩ := exists_posSemidef_det_smul_add hA hB
  have hD := hA.det_pos
  rw [hdet, hdetB, mul_rpow hD.le hQ.det_nonneg, ← mul_assoc, ← rpow_add hD, add_sub_cancel,
    rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_det_convex_one hQ ht0 ht1) hD.le

/-- **Log-concavity of the determinant** (Ky Fan): for positive semidefinite `A, B` and
`t ∈ [0, 1]`, `det A ^ t * det B ^ (1 - t) ≤ det (t • A + (1 - t) • B)`. -/
theorem det_rpow_mul_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.det ^ t * B.det ^ (1 - t) ≤ (t • A + (1 - t) • B).det := by
  have hsum : (t • A + (1 - t) • B).PosSemidef :=
    (hA.smul ht0).add (hB.smul (by linarith))
  by_cases hA0 : A.det = 0
  · rcases ht0.lt_or_eq with ht | ht
    · rw [hA0, zero_rpow ht.ne', zero_mul]
      exact hsum.det_nonneg
    · subst ht
      simp
  · exact det_rpow_mul_le_of_posDef (hA.posDef_iff_det_ne_zero.2 hA0) hB ht0 ht1

end LogDetConcave
