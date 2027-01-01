/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Price

/-!
# Entropy cost near the middle of the cube

The first nonzero term in the entropy deficit at bias x away from
one half is 2x². Retaining this coefficient matters when a reset is
small compared with the width.
-/

open Real

namespace Reliability.ExactMemory.LocalFaults.Supply

variable {x v z n k K : ℝ}

private theorem lower_intercept (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) :
    2 * x ^ 2 ≤ intercept (1 / 2 - x) := by
  have hp : 0 < 1 / 2 - x := by linarith
  have hq : 1 / 2 - x < 1 := by linarith
  have hh := intercept_eq hp hq
  rw [log_div one_ne_zero (show 4 * (1 / 2 - x) * (1 - (1 / 2 - x)) ≠ 0 from
    (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hq)).ne'), log_one] at hh
  have hu := log_le_sub_one_of_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp)
    (sub_pos.mpr hq))
  linarith only [hh, hu]

private theorem upper_slope (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) :
    negLogit (1 / 2 - x) ≤ 4 * x + 16 * x ^ 2 := by
  have hp : 0 < 1 / 2 - x := by linarith
  have hq : 0 < 1 - (1 / 2 - x) := by linarith
  rw [negLogit, ← log_div hq.ne' hp.ne']
  refine (log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]

theorem deficit_cubic (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) :
    log 2 - binEntropy (1 / 2 - x) ≤ (2 + 16 * x) * x ^ 2 := by
  have hi := lower_intercept hx hx'
  unfold intercept at hi
  linarith only [hi, mul_le_mul_of_nonneg_left (upper_slope hx hx') hx]

theorem log_cost (hn : 1 ≤ n) : log (n + 1) + log 2 ≤ 4 * √n := by
  have hp : 0 < n := by linarith
  have hh := log_le_log (by positivity : 0 < n + 1) (show n + 1 ≤ 2 * n by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hh
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at hl
  linarith only [hh, hl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), sqrt_nonneg n]

/-- At width n = k z² take the initial bias v/z. When K ≤ z and
4K√n ≤ k, both the cubic remainder and the logarithmic loss can be
covered by reserving 17/K of the budget in natural units. -/
theorem small_cost (hK : 4 ≤ K) (hn : 1 ≤ n) (hk : 0 < k) (hz : K ≤ z)
    (he : n = k * z ^ 2) (hs : 4 * K * √n ≤ k)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 2 * v ^ 2 + 17 / K ≤ log 2) :
    n * (log 2 - binEntropy (1 / 2 - v / z)) + log (n + 1) + log 2 ≤ k * log 2 := by
  have hp : 0 < K := by linarith
  have hr : 0 < z := hp.trans_le hz
  have hl : v / z ≤ 1 / K := div_le_div₀ zero_le_one hv' hp hz
  have hh := deficit_cubic (div_nonneg hv hr.le) (hl.trans
    (one_div_le_one_div_of_le (by norm_num) hK))
  have hq : (2 + 16 * (v / z)) * v ^ 2 ≤ 2 * v ^ 2 + 16 / K := by
    have hu := mul_le_mul hl (show v ^ 2 ≤ 1 by nlinarith) (sq_nonneg _) (by positivity)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu]
  have hu : n * ((2 + 16 * (v / z)) * (v / z) ^ 2) =
      k * ((2 + 16 * (v / z)) * v ^ 2) := by
    rw [he]
    field_simp
  have ht : 4 * √n ≤ k * (1 / K) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
    linarith only [hs]
  simp only [div_eq_mul_inv] at hh hu hq ha ht ⊢
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ n by linarith),
    hu, mul_le_mul_of_nonneg_left hq hk.le, mul_le_mul_of_nonneg_left ha hk.le, ht, log_cost hn]

end Reliability.ExactMemory.LocalFaults.Supply
