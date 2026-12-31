/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# What is the price of retaining only the classical value of a qubit?

Consider a real variable r ≥ 1 measuring the total space given to
protection, in units of the initial spare space.
We prove the minimum, uniqueness and a dual formula. The cost h of releasing
a qubit is log 2 in the application. We allow any positive cost.

This file concerns the scalar variational problem. The inequalities for
quantum circuits which lead to it are not hypotheses of the proofs here.
-/

namespace Reliability.Price

open Real

noncomputable section

/-- Poisson rate for the count r at mean z. -/
def rate (r z : ℝ) : ℝ := r * log (r / z) - r + z

/-- Poisson rate for a count at most r. -/
def lower (r z : ℝ) : ℝ := if r ≤ z then rate r z else 0

/-- Cost of freeing extra space and asking for sufficiently little noise. -/
def cost (h τ z r : ℝ) : ℝ := (r - 1) * h + τ * lower r z

/-- Lower bound obtained by testing at an exponential parameter t. -/
def test (τ z t : ℝ) : ℝ := τ * (z * (1 - exp (-t)) - t)

/-- The chosen multiple of the spare space. -/
def width (h τ z : ℝ) : ℝ := max 1 (z * exp (-(h / τ)))

/-- The selected exponential parameter. -/
def tilt (h τ z : ℝ) : ℝ := min (h / τ) (max 0 (log z))

/-- The three branches of the value function. -/
def value (h τ z : ℝ) : ℝ :=
  if z ≤ 1 then 0
  else if z ≤ exp (h / τ) then τ * (z - 1 - log z)
  else τ * z * (1 - exp (-(h / τ))) - h

variable {h τ z r t : ℝ}

@[simp] theorem rate_self (hz : 0 < z) : rate z z = 0 := by
  simp [rate, hz.ne']

theorem rate_pos (hr : 0 < r) (hz : 0 < z) (hne : r ≠ z) : 0 < rate r z := by
  have hn : z / r ≠ 1 := by
    intro h
    apply hne
    simpa using ((div_eq_iff hr.ne').mp h).symm
  have ht := log_lt_sub_one_of_pos (div_pos hz hr) hn
  rw [log_div hz.ne' hr.ne'] at ht
  have hu := mul_lt_mul_of_pos_left ht hr
  rw [mul_sub r _ 1, mul_div_cancel₀ _ hr.ne'] at hu
  rw [rate, log_div hr.ne' hz.ne']
  linarith only [hu]

theorem rate_nonneg (hr : 0 < r) (hz : 0 < z) : 0 ≤ rate r z := by
  by_cases hn : r = z
  · rw [hn, rate_self hz]
  · exact (rate_pos hr hz hn).le

theorem lower_eq_zero (hz : 0 < z) (hr : z ≤ r) : lower r z = 0 := by
  rcases hr.eq_or_lt with he | hl
  · rw [← he]
    simp [lower, rate_self hz]
  · simp [lower, hl.not_ge]

/-- Difference between the exact count cost and the exponential test. -/
theorem rate_split (hr : 0 < r) (hz : 0 < z) (t : ℝ) :
    rate r z = z * (1 - exp (-t)) - r * t + rate r (z * exp (-t)) := by
  have he := exp_pos (-t)
  simp only [rate, log_div hr.ne' hz.ne', log_div hr.ne' (mul_pos hz he).ne',
    log_mul hz.ne' he.ne', log_exp]
  ring

theorem lower_bound (hr : 0 < r) (hz : 0 < z) (ht : 0 ≤ t) :
    z * (1 - exp (-t)) - r * t ≤ lower r z := by
  rw [lower]
  split
  · rw [rate_split hr hz t]
    exact le_add_of_nonneg_right (rate_nonneg hr (by positivity))
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) ht,
      rate_split hz hz t, rate_self hz, rate_nonneg hz (mul_pos hz (exp_pos (-t)))]

/-- Any feasible exponential test gives a lower bound for every width. -/
theorem weak_duality (hτ : 0 < τ) (hz : 0 < z) (hr : 1 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ h / τ) : test τ z t ≤ cost h τ z r := by
  have hu := mul_le_mul_of_nonneg_left (lower_bound (by linarith : 0 < r) hz ht) hτ.le
  have hv := mul_le_mul_of_nonneg_left ((le_div_iff₀ hτ).mp ht') (sub_nonneg.mpr hr)
  unfold test cost
  linarith only [hu, hv]


theorem tilt_mem (hh : 0 < h) (hτ : 0 < τ) (z : ℝ) :
    0 ≤ tilt h τ z ∧ tilt h τ z ≤ h / τ :=
  ⟨le_min (div_pos hh hτ).le (le_max_left _ _), min_le_left _ _⟩

theorem width_one (hz' : z ≤ exp (h / τ)) : width h τ z = 1 := by
  rw [width, exp_neg, ← div_eq_mul_inv]
  exact max_eq_left ((div_le_one (exp_pos _)).mpr hz')

theorem width_le (hh : 0 < h) (hτ : 0 < τ) (hz : 1 ≤ z) : width h τ z ≤ z := by
  apply max_le hz
  have he : exp (-(h / τ)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos hh hτ).le)
  exact mul_le_of_le_one_right (zero_le_one.trans hz) he

/-- Primal and dual parameters agree on the mean of the tilted experiment
when the original mean is at least one. -/
theorem match_mean (h τ : ℝ) (hz : 1 ≤ z) :
    z * exp (-tilt h τ z) = width h τ z := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  rw [tilt, max_eq_right (log_nonneg hz)]
  by_cases hle : z ≤ exp (h / τ)
  · rw [min_eq_right ((log_le_iff_le_exp hz₀).mpr hle), exp_neg, exp_log hz₀,
      mul_inv_cancel₀ hz₀.ne', width_one hle]
  · have hl := lt_of_not_ge hle
    rw [min_eq_left ((lt_log_iff_exp_lt hz₀).mpr hl).le, width, exp_neg, ← div_eq_mul_inv]
    exact (max_eq_right ((one_le_div (exp_pos _)).mpr hl.le)).symm

/-- Evaluation of the test in the three regimes. -/
theorem test_value (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z) :
    test τ z (tilt h τ z) = value h τ z := by
  unfold test tilt value
  split
  · rename_i hle
    rw [max_eq_left (log_nonpos hz.le hle), min_eq_right (div_pos hh hτ).le]
    simp
  · rename_i hle
    rw [max_eq_right (log_nonneg (le_of_not_ge hle))]
    split
    · rename_i hze
      rw [min_eq_right ((log_le_iff_le_exp hz).mpr hze), exp_neg, exp_log hz,
        mul_sub z, mul_one, mul_inv_cancel₀ hz.ne']
    · rename_i hze
      rw [min_eq_left ((lt_log_iff_exp_lt hz).mpr (lt_of_not_ge hze)).le,
        mul_sub, mul_div_cancel₀ _ hτ.ne', ← mul_assoc]

/-- At the chosen width the count test and the total cost coincide. -/
theorem strong_duality (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z) :
    cost h τ z (width h τ z) = test τ z (tilt h τ z) := by
  rw [cost, test]
  by_cases hle : z ≤ 1
  · have he := one_le_exp_iff.mpr (div_pos hh hτ).le
    rw [width_one (hle.trans he), lower_eq_zero hz hle, tilt,
      max_eq_left (log_nonpos hz.le hle), min_eq_right (div_pos hh hτ).le]
    simp
  · have hz' := le_of_not_ge hle
    have hw : 0 < width h τ z := zero_lt_one.trans_le (le_max_left _ _)
    rw [lower, ite_eq_left (width_le hh hτ hz'), rate_split hw hz (tilt h τ z),
      match_mean h τ hz', rate_self hw]
    by_cases hze : z ≤ exp (h / τ)
    · rw [width_one hze]
      ring
    · have he := (lt_log_iff_exp_lt hz).mpr (lt_of_not_ge hze)
      rw [tilt, min_eq_left (he.le.trans (le_max_right _ _))]
      field_simp
      ring

/-- The selected width attains the stated value. -/
theorem attains (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z) :
    cost h τ z (width h τ z) = value h τ z :=
  (strong_duality hh hτ hz).trans (test_value hh hτ hz)

/-- No other feasible width lowers the cost. -/
theorem minimum (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z) (hr : 1 ≤ r) :
    value h τ z ≤ cost h τ z r := by
  rw [← test_value hh hτ hz]
  exact weak_duality hτ hz hr (tilt_mem hh hτ z).1 (tilt_mem hh hτ z).2

/-- No other feasible test raises the bound. -/
theorem maximum (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z)
    (ht : 0 ≤ t) (ht' : t ≤ h / τ) : test τ z t ≤ value h τ z := by
  rw [← attains hh hτ hz]
  exact weak_duality hτ hz (le_max_left _ _) ht ht'

/-- On the active count constraint the excess includes the full divergence
from the chosen width. -/
theorem stability (hh : 0 < h) (hτ : 0 < τ) (hr : 1 ≤ r) (hrz : r ≤ z) :
    value h τ z + τ * rate r (width h τ z) ≤ cost h τ z r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hzu := hr.trans hrz
  have hv := mul_le_mul_of_nonneg_left ((le_div_iff₀ hτ).mp (tilt_mem hh hτ z).2)
    (sub_nonneg.mpr hr)
  rw [← test_value hh hτ (hr₀.trans_le hrz), cost, lower, ite_eq_left hrz, test,
    rate_split hr₀ (hr₀.trans_le hrz) (tilt h τ z), match_mean h τ hzu]
  linarith only [hv]

/-- Every distinct width is strictly more costly, including to the right
of the mean, where the lower-tail term is identically zero. -/
theorem unique (hh : 0 < h) (hτ : 0 < τ) (hz : 0 < z) (hr : 1 ≤ r)
    (hne : r ≠ width h τ z) : value h τ z < cost h τ z r := by
  have hw : 0 < width h τ z := zero_lt_one.trans_le (le_max_left _ _)
  by_cases hrz : r ≤ z
  · have hu := rate_pos (zero_lt_one.trans_le hr) hw hne
    exact (lt_add_of_pos_right _ (mul_pos hτ hu)).trans_le (stability hh hτ hr hrz)
  have hl := lt_of_not_ge hrz
  by_cases hzu : 1 ≤ z
  · refine (minimum hh hτ hz hzu).trans_lt ?_
    rw [cost, cost, lower_eq_zero hz le_rfl, lower_eq_zero hz hl.le]
    exact add_lt_add_left (mul_lt_mul_of_pos_right (sub_lt_sub_right hl 1) hh) _
  have hlt := lt_of_not_ge hzu
  rw [width_one (hlt.le.trans (one_le_exp_iff.mpr (div_pos hh hτ).le))] at hne
  rw [value, ite_eq_left hlt.le, cost, lower_eq_zero hz hl.le, mul_zero, add_zero]
  exact mul_pos (sub_pos.mpr (hr.lt_of_ne hne.symm)) hh


end

end Reliability.Price
