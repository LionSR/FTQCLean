/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith

/-!
# A Chebyshev polynomial for weights between d and n

The affine map sending d to 1 and n to −1 sends zero beyond the
endpoint by 2d/(n−d). The growth there is useful for comparing the
dimensions of a subsystem before and after a burst of errors.
-/

open Real Polynomial Polynomial.Chebyshev

noncomputable section

namespace Reliability.Window

variable {n d : ℕ}

/-- Hyperbolic distance of the extrapolation point from the endpoint. -/
def angle (n d : ℕ) : ℝ := arcosh (((n : ℝ) + d) / (n - (d : ℝ)))

/-- Chebyshev test of order t on the interval [d,n]. -/
def test (n d t : ℕ) : ℝ[X] :=
  (T ℝ t).comp (C ((n : ℝ) - d)⁻¹ * (C ((n : ℝ) + d) - C 2 * X))

theorem degree (n d t : ℕ) : (test n d t).natDegree ≤ t := by
  rw [test, natDegree_comp, natDegree_T, Int.natAbs_natCast]
  conv_rhs => rw [← Nat.mul_one t]
  apply Nat.mul_le_mul_left
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.zero_add]
  refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; decide) ?_)
  exact natDegree_mul_le.trans (by simp)

theorem eval (n d t : ℕ) (x : ℝ) :
    (test n d t).eval x = (T ℝ t).eval (((n : ℝ) + d - 2 * x) / (n - (d : ℝ))) := by
  simp only [test, eval_comp, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv]
  rw [mul_comm ((n : ℝ) - d)⁻¹]

theorem bounded (hd : d < n) (t : ℕ) {x : ℝ} (hl : d ≤ x) (hu : x ≤ n) :
    |(test n d t).eval x| ≤ 1 := by
  have hh : 0 < (n : ℝ) - d := sub_pos.mpr (by exact_mod_cast hd)
  rw [eval]
  refine abs_eval_T_real_le_one _ ?_
  rw [abs_le, le_div_iff₀ hh, div_le_iff₀ hh]
  constructor <;> linarith

theorem beyond (hd : d < n) (t : ℕ) {x : ℝ} (hx : x ≤ d) :
    1 ≤ (test n d t).eval x := by
  rw [eval]
  apply one_le_eval_T_real
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hd))]
  linarith

theorem argument (hd : d < n) :
    1 ≤ ((n : ℝ) + d) / (n - (d : ℝ)) := by
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hd))]
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem at_zero (hd : d < n) (t : ℕ) :
    (test n d t).eval 0 = cosh ((t : ℝ) * angle n d) := by
  rw [eval, mul_zero, sub_zero, ← cosh_arcosh (argument hd), T_real_cosh, Int.cast_natCast]
  rfl

/-- Shift the test up to make it nonnegative on the whole weight range. -/
def positive (n d t : ℕ) : ℝ[X] := C (1 / 2) * (1 + test n d t)

theorem degree_positive (n d t : ℕ) : (positive n d t).natDegree ≤ t := by
  unfold positive
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.zero_add]
  exact (natDegree_add_le _ _).trans (max_le (by simp) (degree _ _ _))

theorem nonneg (hd : d < n) (t : ℕ) {x : ℝ} (hu : x ≤ n) :
    0 ≤ (positive n d t).eval x := by
  rw [positive, eval_mul, eval_C, eval_add, eval_one]
  rcases le_total x (d : ℝ) with hl | hl
  · linarith only [beyond hd t hl]
  linarith only [(abs_le.mp (bounded hd t hl hu)).1]

theorem upper (hd : d < n) (t : ℕ) {x : ℝ} (hl : d ≤ x) (hu : x ≤ n) :
    (positive n d t).eval x ≤ 1 := by
  rw [positive, eval_mul, eval_C, eval_add, eval_one]
  linarith only [(abs_le.mp (bounded hd t hl hu)).2]

theorem positive_zero (hd : d < n) (t : ℕ) :
    (positive n d t).eval 0 = cosh ((t : ℝ) * angle n d / 2) ^ 2 := by
  rw [positive, eval_mul, eval_C, eval_add, eval_one, at_zero hd]
  have hh := cosh_two_mul ((t : ℝ) * angle n d / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  linarith only [hh, cosh_sq_sub_sinh_sq ((t : ℝ) * angle n d / 2)]

end Reliability.Window

end
