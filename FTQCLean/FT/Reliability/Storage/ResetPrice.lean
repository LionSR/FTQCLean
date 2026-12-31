/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Entropy cost of moving away from half filling

All logarithms in this file are natural. At a bias p below one half,
the slope of binary entropy converts changes in radius to changes in
the logarithm of a volume. The intercept of its tangent above the
maximum entropy will account for one use of a supply of fresh qubits.
-/

open Real

noncomputable section

namespace Reliability.ExactMemory.LocalFaults.Supply

/-- Derivative of binary entropy at an interior point. -/
def slope (p : ℝ) : ℝ := log (1 - p) - log p

/-- Height of the tangent above the entropy at one half. -/
def intercept (p : ℝ) : ℝ := binEntropy p + (1 / 2 - p) * slope p - log 2

variable {p q : ℝ}

theorem slope_pos (hp : 0 < p) (hp' : p < 1 / 2) : 0 < slope p :=
  sub_pos.mpr (log_lt_log hp (by linarith))

theorem slope_anti (hp : 0 < p) (he : p ≤ q) (hq : q < 1) : slope q ≤ slope p :=
  sub_le_sub (log_le_log (by linarith) (by linarith)) (log_le_log hp he)

private theorem balance (hp : 0 < p) (hq : 0 < q) :
    q * (log p - log q) ≤ p - q := by
  rw [← log_div hp.ne' hq.ne']
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  rwa [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at hh

/-- Tangent inequality with both points in the interior. -/
theorem tangent (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    binEntropy q ≤ binEntropy p + (q - p) * slope p := by
  simp only [binEntropy, log_inv, slope]
  linarith only [balance hp hq, balance (sub_pos.mpr hp') (sub_pos.mpr hq')]

theorem intercept_nonneg (hp : 0 < p) (hp' : p < 1) : 0 ≤ intercept p := by
  have hh := tangent (q := 2⁻¹) hp hp' (by norm_num) (by norm_num)
  rw [binEntropy_two_inv] at hh
  simpa only [intercept, sub_nonneg, one_div] using hh

theorem intercept_eq (hp : 0 < p) (hp' : p < 1) :
    2 * intercept p = log (1 / (4 * p * (1 - p))) := by
  have h : 0 < 1 - p := sub_pos.mpr hp'
  simp only [intercept, slope, binEntropy, log_inv]
  rw [log_div one_ne_zero (by positivity), log_one,
    log_mul (by positivity) h.ne', log_mul (by norm_num) hp.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

/-- The gap at one half is at most quadratic as the bias tends to
one half. -/
theorem intercept_upper (hp : 0 < p) (hp' : p < 1) :
    2 * intercept p ≤ (1 - 2 * p) ^ 2 / (4 * p * (1 - p)) := by
  have h : 0 < 1 - p := sub_pos.mpr hp'
  rw [intercept_eq hp hp']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

end Reliability.ExactMemory.LocalFaults.Supply

end
