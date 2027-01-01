/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.ScoreFrame

/-!
# Probability bounds for projection tests

For the secant argument, retain the unit probability ceiling even
when a fault-tolerant overlap estimate would give a larger number.
The rectangular matrices can carry an arbitrary reference system.
-/

open Matrix Finset Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.MatrixScore

variable {δ I : Type} [Fintype δ] [DecidableEq δ] [Fintype I]
  {C : StabCode δ} {η : ℝ} {T : Matrix (δ → F2) I ℂ → ℝ}

theorem ceiling (h : MatrixScore C η 1 T) (hη : 0 ≤ η) : MatrixScore C 0 1 T := by
  refine ⟨h.positive, h.nonneg, fun Y D m hm => ?_⟩
  refine le_trans ?_ (h.cut Y D m hm)
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη (by positivity)))
    (mul_nonneg zero_le_one (h.nonneg Y))

/-- Orthogonal projection is a contraction in the Frobenius norm. -/
theorem project_ceiling (C : StabCode δ) (Q : QCode (δ → F2)) :
    MatrixScore C 0 1 (fun Y : Matrix (δ → F2) I ℂ => ‖Q.projMatrix * Y‖ ^ 2) := by
  refine ⟨zero_lt_one, fun _ => sq_nonneg _, fun Y D m _ => ?_⟩
  rw [mul_zero, exp_zero, one_mul, one_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
  rw [frobenius_sq_cols, frobenius_sq_cols]
  refine sum_le_sum fun i _ => ?_
  rw [col_mul_eq_mulVec_col, Submodule.toLp_projMatrix_mulVec]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le ..) 2

end AtomArray.Transport.MatrixScore
