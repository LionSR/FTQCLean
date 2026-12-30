/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.Binary.WeightFloor
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bounding the light layers of the binary cube

Well below the median, the cumulative savings relative to a fixed
price are within a constant of the size of one shell. The estimate
keeps the factorial in the leading term even for a growing price.
-/

open Finset

namespace F2.WeightFloor

variable {r r' w : ℕ}

theorem saving_mono (hr : r ≤ r') (w : ℕ) : saving r w ≤ saving r' w :=
  sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose j hr)

theorem saving_succ (r w : ℕ) :
    saving r (w + 1) = saving r w + ∑ j ∈ range (w + 1), r.choose j := by
  rw [saving, saving, sum_range_succ, sum_range_succ _ w, ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show w + 1 - j = w - j + 1 by omega, mul_add, mul_one]
  simp

theorem two_choose_le (hw : 3 * (w + 1) ≤ r + 1) :
    2 * r.choose w ≤ r.choose (w + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w + 1 by omega)
  rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The last layer alone gives at least half of this tail. -/
theorem sum_choose_le_twice (hw : 3 * w ≤ r + 1) :
    ∑ j ∈ range (w + 1), r.choose j ≤ 2 * r.choose w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ]
    have h₁ := ih (by omega)
    have h₂ := two_choose_le hw
    omega

/-- Within the lower third of the cube a single binomial
coefficient controls the entire weighted saving. -/
theorem saving_le_four (hw : 3 * w ≤ r + 1) :
    saving r (w + 1) ≤ 4 * r.choose w := by
  induction w with
  | zero => simp [saving]
  | succ w ih =>
    rw [saving_succ]
    have h₁ := ih (by omega)
    have h₂ := two_choose_le hw
    have h₃ := sum_choose_le_twice hw
    omega

theorem saving_le_power (hw : 3 * w ≤ r + 1) : saving r (w + 1) ≤ 4 * r ^ w :=
  (saving_le_four hw).trans (Nat.mul_le_mul_left 4 (Nat.choose_le_pow _ _))

/-- Tilted binomial estimate. The price difference of a column
`j ≤ w` is at most `b^(w-j)`. The bound is useful when the
number of rows is a multiple of `b`. -/
theorem saving_tilt {b : ℕ} (hb : 2 ≤ b) (hw : w ≤ r) :
    saving r (w + 1) * b ^ r ≤ b ^ w * (1 + b) ^ r := by
  rw [saving, sum_mul, add_pow, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hw)))
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hv : w + 1 - i ≤ b ^ (w - i) := by
    rw [show w + 1 - i = w - i + 1 by omega]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  have ht : b ^ (w - i) * b ^ r = b ^ w * b ^ (r - i) := by
    rw [← pow_add, ← pow_add, show w - i + r = w + (r - i) by omega]
  rw [one_pow, one_mul, Nat.cast_id, mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)).trans_eq ?_
  rw [ht]
  ring

theorem saving_blocks {a b : ℕ} (hb : 2 ≤ b) (hw : w ≤ a * b) :
    saving (a * b) (w + 1) ≤ 3 ^ a * b ^ w := by
  have h : (1 + b) ^ b ≤ 3 * b ^ b := by
    have hp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hu := (Real.one_add_div_pow_le_exp (m := b) (x := 1) (by linarith)).trans
      Real.exp_one_lt_three.le
    rw [show 1 + 1 / (b : ℝ) = (1 + b) / (b : ℝ) by field_simp; ring, div_pow,
      div_le_iff₀ (by positivity)] at hu
    exact_mod_cast hu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b ^ (a * b) from pow_pos (by omega) _)
  refine (saving_tilt hb hw).trans ?_
  rw [mul_comm a b, pow_mul, pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h a)).trans_eq ?_
  rw [mul_pow]
  ring

end F2.WeightFloor
