/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# The scalar threshold calculation in published Definition 24

The positive fixed point in Eq. (8.5) has exponent `-1/k`, not
`-k` as printed in Eq. (8.6). This is separate from verifying the
operator-product premise in the source's Lemma 12.
-/

namespace FTQCLean.AharonovBenOr

theorem generalNoise_rate_decreases_iff {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {k : Nat} (hk : k ≠ 0) :
    c * (2 * η) ^ (k + 1) < 2 * η ↔ η < c ^ (-(1 : ℝ) / k) / 2 := by
  have hη' : 0 < 2 * η := by positivity
  calc
    _ ↔ c * (2 * η) ^ k < 1 := by
      rw [pow_succ, ← mul_assoc]
      have h : (c * (2 * η) ^ k) * (2 * η) < 1 * (2 * η) ↔
          c * (2 * η) ^ k < 1 := mul_lt_mul_iff_left₀ hη'
      simpa only [one_mul] using h
    _ ↔ 2 * η < c ^ (-(1 : ℝ) / k) := mul_pow_lt_one_iff_lt_rpow hc hη'.le hk
    _ ↔ _ := by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm η]

/-- At `k > 1` the printed expression is strictly smaller than the
fixed point when the coefficient exceeds one. It can be a conservative
choice, but is not the stated solution of the fixed-point equation. -/
theorem printed_generalNoise_rate_lt_corrected {c : ℝ} (hc : 1 < c)
    {k : Nat} (hk : 1 < k) :
    c ^ (-(k : ℝ)) / 2 < c ^ (-(1 : ℝ) / k) / 2 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.rpow_lt_rpow_of_exponent_lt hc
  rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ (zero_lt_one.trans hk')]
  nlinarith

end FTQCLean.AharonovBenOr
