/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of unequal blocks

We give two lower bounds on the derivative of the two-point entropy
deficit with respect to the logarithm of the odds ratio. We take the
derivative before making the two substitutions for the argument.
-/

open Real

namespace Reliability.Weighted

noncomputable section

/-- Ratio of the squared norm increment to the initial squared norm. -/
def ratio (r x : ℝ) : ℝ := x * (x + 2) / (r ^ 2 + 1)

/-- Derivative of the two-point deficit in logarithmic odds coordinates. -/
def slope (r x : ℝ) : ℝ :=
  r ^ 2 * ((r ^ 2 - 1 - 2 * log r) / (r ^ 2 - 1) ^ 2 -
    (ratio r x - log (1 + ratio r x)) / x ^ 2)

/-- Integral of the upper bound for the derivative of the off-diagonal term. -/
def charge (r : ℝ) : ℝ := (r ^ 2 - 1 - 2 * r * log r) / (2 * (r - 1) ^ 2)

/-- The off-diagonal excess vanishes beyond this point. -/
def cutoff (r : ℝ) : ℝ := 2 * r * (r - 1) / (r + 1)

private def cubic (w : ℝ) : ℝ := 2 * (w + w ^ 3 / 3)

private theorem cubic_le {y : ℝ} (hy : 1 ≤ y) :
    cubic ((y - 1) / (y + 1)) ≤ log y := by
  have hp : 0 < y + 1 := by linarith
  have h₀ : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) hp.le
  have h₁ : (y - 1) / (y + 1) < 1 := (div_lt_one hp).2 (by linarith)
  have he : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    apply (div_eq_iff (by linarith : 1 - (y - 1) / (y + 1) ≠ 0)).2
    field_simp
    ring
  have hs := Real.sum_range_le_log_div h₀ h₁ 2
  rw [he, Finset.sum_range_succ, Finset.sum_range_one] at hs
  unfold cubic
  norm_num at hs
  linarith

/-- The first term of the same logarithmic lower bound. -/
theorem log_lower {z : ℝ} (hz : 0 ≤ z) : 2 * z / (2 + z) ≤ log (1 + z) := by
  have hc := cubic_le (show 1 ≤ 1 + z by linarith)
  rw [show (1 + z - 1) / (1 + z + 1) = z / (2 + z) by ring] at hc
  unfold cubic at hc
  rw [mul_div_assoc]
  have hp : 0 ≤ (z / (2 + z)) ^ 3 := by positivity
  linarith

private def lower (r x c w y : ℝ) : ℝ :=
  r ^ 2 * ((r ^ 2 - 1 - 2 * cubic w) / (r ^ 2 - 1) ^ 2 -
    (ratio r x - cubic y) / x ^ 2) -
  c * ((r ^ 2 - 1 - 2 * r * cubic w) / (2 * (r - 1) ^ 2))

private theorem lower_le {r x c w y : ℝ} (hr : 1 < r) (hx : 0 < x)
    (hc : 3 / 4 ≤ c) (hw : w = (r - 1) / (r + 1))
    (hy : y = ratio r x / (ratio r x + 2)) :
    lower r x c w y ≤ slope r x - c * charge r := by
  have hp : 0 < r := by linarith
  have hm : 0 < r - 1 := by linarith
  have hsq : 0 < r ^ 2 - 1 := by nlinarith
  have h₁ : cubic w ≤ log r := hw ▸ cubic_le hr.le
  have h₂ : cubic y ≤ log (1 + ratio r x) := by
    rw [hy, show ratio r x / (ratio r x + 2) =
      (1 + ratio r x - 1) / (1 + ratio r x + 1) by ring]
    exact cubic_le (by unfold ratio; simp only [le_add_iff_nonneg_right]; positivity)
  have h₃ : 0 ≤ r * (c * (r + 1) ^ 2 - 2 * r) / (r ^ 2 - 1) ^ 2 := by
    have hu := mul_le_mul_of_nonneg_right hc (sq_nonneg (r + 1))
    exact div_nonneg (mul_nonneg hp.le (by nlinarith [sq_nonneg (r - 1)])) (sq_nonneg _)
  rw [← sub_nonneg]
  convert add_nonneg (mul_nonneg h₃ (sub_nonneg.mpr h₁))
    (mul_nonneg (show 0 ≤ r ^ 2 / x ^ 2 by positivity) (sub_nonneg.mpr h₂)) using 1
  unfold slope charge lower
  field_simp
  ring

private theorem weight_pos {u : ℝ} (hu : 0 < u) :
    0 < 3 * u ^ 2 + 3 * u + 1 := by positivity

private theorem scale_pos {u : ℝ} (hu : 0 < u) :
    0 < (1 + 2 * u) ^ 2 - 1 := by nlinarith

set_option maxHeartbeats 1600000 in
-- Clearing the denominators and normalizing both polynomial products is expensive.
private theorem first_pos {u : ℝ} (hu : 0 < u) :
    0 < lower (1 + 2 * u) (2 * u) 1 (u / (1 + u))
      (u * (u + 1) / (3 * u ^ 2 + 3 * u + 1)) := by
  let p := 10 + 139 * u + 899 * u ^ 2 + 3550 * u ^ 3 + 9459 * u ^ 4 +
    17762 * u ^ 5 + 23845 * u ^ 6 + 22715 * u ^ 7 + 14880 * u ^ 8 +
    6258 * u ^ 9 + 1456 * u ^ 10 + 124 * u ^ 11
  let q := 12 * (1 + u) ^ 5 * (2 * u ^ 2 + 2 * u + 1) * (3 * u ^ 2 + 3 * u + 1) ^ 3
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have h₁ := weight_pos hu
  have h₂ := scale_pos hu
  have h₃ : 0 < 1 + 2 * u - 1 := by linarith
  convert (show 0 < u ^ 2 * p / q by positivity) using 1
  unfold lower ratio cubic p q
  field_simp
  ring

set_option maxHeartbeats 1600000 in
-- Clearing the denominators and normalizing both polynomial products is expensive.
private theorem second_pos {u : ℝ} (hu : 0 < u) :
    0 < lower (1 + 2 * u) (cutoff (1 + 2 * u)) (3 / 4) (u / (1 + u))
      (u * (1 + 2 * u) / (3 * u ^ 2 + 3 * u + 1)) := by
  let p := 2 + 38 * u + 283 * u ^ 2 + 1171 * u ^ 3 + 3061 * u ^ 4 +
    5328 * u ^ 5 + 6236 * u ^ 6 + 4766 * u ^ 7 + 2175 * u ^ 8 +
    461 * u ^ 9 + 5 * u ^ 10
  let q := 24 * (1 + u) ^ 5 * (3 * u ^ 2 + 3 * u + 1) ^ 3
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have h₁ := weight_pos hu
  have h₂ := scale_pos hu
  have h₃ : 0 < 1 + 2 * u - 1 := by linarith
  convert (show 0 < u * p / q by positivity) using 1
  unfold lower ratio cubic cutoff p q
  field_simp
  ring

/-- First slope estimate, valid for every real square root of the
odds ratio above one. -/
theorem first_slope {r : ℝ} (hr : 1 < r) : charge r < slope r (r - 1) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ r = 1 + 2 * u :=
    ⟨(r - 1) / 2, by linarith, by ring⟩
  rw [show 1 + 2 * u - 1 = 2 * u by ring]
  have hl := lower_le (show 1 < 1 + 2 * u by linarith) (show 0 < 2 * u by positivity)
    (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    (show u / (1 + u) = (1 + 2 * u - 1) / (1 + 2 * u + 1) by field_simp; ring)
    (show u * (u + 1) / (3 * u ^ 2 + 3 * u + 1) =
      ratio (1 + 2 * u) (2 * u) / (ratio (1 + 2 * u) (2 * u) + 2) by
        unfold ratio
        field_simp
        ring)
  simpa only [one_mul] using sub_pos.mp (lt_of_lt_of_le (first_pos hu) hl)

/-- Second slope estimate, at the edge of the range where a
positive off-diagonal term can occur. -/
theorem second_slope {r : ℝ} (hr : 1 < r) :
    3 / 4 * charge r < slope r (cutoff r) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ r = 1 + 2 * u :=
    ⟨(r - 1) / 2, by linarith, by ring⟩
  have ht : 0 < 1 + 2 * u - 1 := by linarith
  have hc : 0 < cutoff (1 + 2 * u) := by unfold cutoff; positivity
  have hl := lower_le (show 1 < 1 + 2 * u by linarith) hc
    (le_refl ((3 : ℝ) / 4))
    (show u / (1 + u) = (1 + 2 * u - 1) / (1 + 2 * u + 1) by field_simp; ring)
    (show u * (1 + 2 * u) / (3 * u ^ 2 + 3 * u + 1) =
        ratio (1 + 2 * u) (cutoff (1 + 2 * u)) /
          (ratio (1 + 2 * u) (cutoff (1 + 2 * u)) + 2) by
        apply (eq_div_iff (by unfold ratio; positivity)).2
        unfold ratio cutoff
        field_simp
        ring)
  exact sub_pos.mp (lt_of_lt_of_le (second_pos hu) hl)

end

end Reliability.Weighted
