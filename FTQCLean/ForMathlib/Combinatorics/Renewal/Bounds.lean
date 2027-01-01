/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Order
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Local stability of the renewal coefficients

Stability of the cumulative renewal mass on a segment of D widths
costs order (1-wt) D². Individual coefficients have a stronger
stability scale. After multiplying by the width, their perturbation
is only of order (1-wt) D.
-/

open Finset

namespace Renewal

variable {w n : ℕ} {t D : ℝ}

private theorem critical_step (hw : 0 < w) (n : ℕ) :
    w * count w (1 / w) (n + 1) =
      ∑ i ∈ range (min w (n + 1)), count w (1 / w) (n - i) := by
  rw [count, ← mul_assoc, mul_one_div, div_self (by positivity), one_mul]

/-- At criticality every noninitial coefficient is between 1/w and 3/w. -/
theorem critical_count (hw : 0 < w) (n : ℕ) :
    1 ≤ w * count w (1 / w) (n + 1) ∧ w * count w (1 / w) (n + 1) ≤ 3 := by
  have hw' : 0 < (w : ℝ) := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [critical_step hw]
    rcases le_or_gt (n + 1) w with hn | hn
    · have he := sum_range_reflect (count w (1 / w)) (n + 1)
      rw [Nat.add_sub_cancel] at he
      rw [min_eq_right hn, he]
      change 1 ≤ mass w (1 / w) (n + 1) ∧ mass w (1 / w) (n + 1) ≤ 3
      constructor
      · have hs := mass_mono (t := 1 / (w : ℝ)) (by positivity) w
          (show 1 ≤ n + 1 by omega)
        simpa [mass] using hs
      have hm := mass_upper hw (by positivity : 0 ≤ 1 / (w : ℝ))
        (by field_simp; exact le_rfl) (n + 1)
      apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) + 1 by positivity)
      linarith only [hm, show (↑(n + 1) : ℝ) ≤ w by exact_mod_cast hn]
    rw [min_eq_left hn.le]
    have hh (i) (hi : i ∈ range w) :
        1 ≤ w * count w (1 / w) (n - i) ∧ w * count w (1 / w) (n - i) ≤ 3 := by
      have := mem_range.1 hi
      rw [show n - i = n - i - 1 + 1 by omega]
      exact ih _ (by omega)
    have hl := sum_le_sum fun i hi => (hh i hi).1
    have hu := sum_le_sum fun i hi => (hh i hi).2
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hl hu
    exact ⟨le_of_mul_le_mul_left hl hw', le_of_mul_le_mul_left hu hw'⟩

/-- The pointwise perturbation is controlled by one cumulative
mass, independent of any smoothness of the coefficient sequence. -/
theorem count_error (hw : 0 < w) (ht : 0 ≤ t) (hu : w * t ≤ 1) (n : ℕ) :
    w * (count w (1 / w) n - count w t n) ≤ 3 * (1 - w * t) * mass w t n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _ | n := n
    · simp
    let m := min w (n + 1)
    have hs := sum_le_sum (s := range m) fun i _ => ih (n - i) (by omega)
    rw [← mul_sum, sum_sub_distrib, ← critical_step hw, ← mul_sum] at hs
    have hb := sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left w (n + 1)))
      (f := fun i => mass w t (n - i)) (fun _ _ _ => mass_nonneg ht _ _)
    have ha := hs.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (sub_nonneg.2 hu)))
    conv_lhs => rhs; rhs; rw [count]
    rw [recurrence]
    linarith only [mul_le_mul_of_nonneg_left ha ht,
      mul_le_mul_of_nonneg_left (critical_count hw n).2 (sub_nonneg.2 hu)]

/-- Uniform coefficient accuracy throughout D widths. -/
theorem count_close (hw : 0 < w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1) (hn : (n : ℝ) ≤ D * w) :
    count w (1 / w) n - count w t n ≤ t / 256 := by
  have hm : mass w t n ≤ 2 * D + 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) + 1 by positivity)
    linarith only [hn, mass_upper hw ht hu n, hD]
  have hl : 15 / 16 ≤ w * t := by
    linarith only [hd, mul_le_mul_of_nonneg_left hD (sub_nonneg.2 hu)]
  apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) by positivity)
  linarith only [count_error hw ht hu n, hl, hd, mul_le_mul_of_nonneg_left
    (show 6 * mass w t n ≤ 15 * D by linarith only [hm, hD]) (sub_nonneg.2 hu)]

/-- Uniform slack in the critical tail compared with any subcritical
prefix of complementary length. -/
theorem tail_slack (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1) {r j : ℕ}
    (hj : j < r - 2 * w) :
    mass w t (j + 1) + 1 / 6 ≤
      ∑ i ∈ Ico (r - 2 * w - j) (r - w), count w (1 / w) i := by
  rw [sum_Ico_eq_sub _ (by omega : r - 2 * w - j ≤ r - w)]
  change _ ≤ mass w (1 / w) (r - w) - mass w (1 / w) (r - 2 * w - j)
  have hw₀ : 0 < w := by omega
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hl := mass_lower hw (by omega : 0 < r - w)
  have ha := mass_upper hw₀ ht hu (j + 1)
  have hb := mass_upper hw₀ (by positivity : 0 ≤ 1 / (w : ℝ))
    (by field_simp; exact le_rfl) (r - 2 * w - j)
  rw [Nat.cast_sub (by omega : w ≤ r)] at hl
  rw [Nat.cast_sub hj.le, Nat.cast_sub (by omega : 2 * w ≤ r)] at hb
  push_cast at ha hb
  apply le_of_mul_le_mul_left _ (show 0 < (w : ℝ) + 1 by positivity)
  linarith only [ha, hb, hl, hw']

end Renewal
