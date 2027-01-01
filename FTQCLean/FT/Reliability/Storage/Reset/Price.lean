/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.ForMathlib.Analysis.BernoulliBounds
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

/-- Height of the tangent above the entropy at one half. -/
def intercept (p : ℝ) : ℝ := binEntropy p + (1 / 2 - p) * negLogit p - log 2

variable {p q : ℝ}

/-- Tangent inequality with both points in the interior. -/
theorem tangent (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    binEntropy q ≤ binEntropy p + (q - p) * negLogit p := by
  simp only [binEntropy, log_inv, negLogit]
  linarith only [BernoulliShift.log_ratio_le hp hq,
    BernoulliShift.log_ratio_le (sub_pos.mpr hp') (sub_pos.mpr hq')]

theorem intercept_nonneg (hp : 0 < p) (hp' : p < 1) : 0 ≤ intercept p := by
  have hh := tangent (q := 2⁻¹) hp hp' (by norm_num) (by norm_num)
  rw [binEntropy_two_inv] at hh
  simpa only [intercept, sub_nonneg, one_div] using hh

theorem intercept_eq (hp : 0 < p) (hp' : p < 1) :
    2 * intercept p = log (1 / (4 * p * (1 - p))) := by
  have h : 0 < 1 - p := sub_pos.mpr hp'
  simp only [intercept, negLogit, binEntropy, log_inv]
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
