/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Strong
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coherent information carried over a single time interval

Measure time `x` in units of the dephasing time. We study the
contribution `x * phaseCapacity x` of one uninterrupted interval.
Its increasing part is concave and its tail decreases. This allows
a bound on total storage using both the number and the combined
length of the intervals.
-/

open Real Set

namespace KrausFamily

variable {x : ℝ}

/-- Dephasing capacity in nats at dimensionless time `x`. -/
noncomputable def phaseCapacity (x : ℝ) : ℝ := phaseInfo ((1 - exp (-x)) / 2)

/-- Rate of capacity loss for strictly positive time. -/
noncomputable def decayRate (x : ℝ) : ℝ :=
  exp (-x) * (1 / 2 * log ((1 + exp (-x)) / (1 - exp (-x))))

/-- Slope of the interval contribution at a positive time. -/
noncomputable def intervalSlope (x : ℝ) : ℝ := phaseCapacity x - x * decayRate x

theorem phaseCapacity_eq (x : ℝ) :
    phaseCapacity x = ((1 + exp (-x)) * log (1 + exp (-x)) +
      (1 - exp (-x)) * log (1 - exp (-x))) / 2 := by
  rw [phaseCapacity, phaseInfo, show 2 * (1 - (1 - exp (-x)) / 2) = 1 + exp (-x) by ring,
    mul_div_cancel₀ _ two_ne_zero]
  ring

private theorem visible (hx : 0 < x) : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

private theorem half_log_bounds (hx : 0 < x) :
    exp (-x) ^ 2 ≤ decayRate x ∧ decayRate x ≤ exp (-x) ^ 2 / (1 - exp (-x) ^ 2) := by
  have hl := sum_range_le_log_div (exp_pos _).le (visible hx) 1
  have hu := log_div_le_sum_range_add (exp_pos _).le (visible hx) 0
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    pow_one, div_one, Finset.range_zero, Finset.sum_empty] at hl hu
  rw [decayRate, sq]
  exact ⟨mul_le_mul_of_nonneg_left hl (exp_pos _).le, by
    simpa only [sq, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hu (exp_pos (-x)).le⟩

private theorem capacity_deriv (hx : 0 < x) :
    HasDerivAt phaseCapacity (-decayRate x) x := by
  have hd : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have hu := (hasDerivAt_mul_log (by positivity : 1 + exp (-x) ≠ 0)).comp x (hd.const_add 1)
  have hv := (hasDerivAt_mul_log (sub_pos.mpr (visible hx)).ne').comp x (hd.const_sub 1)
  rw [funext phaseCapacity_eq]
  convert (hu.add hv).div_const 2 using 1
  · rfl
  rw [decayRate, log_div (by positivity) (sub_pos.mpr (visible hx)).ne']
  ring

private theorem decay_deriv (hx : 0 < x) :
    HasDerivAt decayRate (-decayRate x - exp (-x) ^ 2 / (1 - exp (-x) ^ 2)) x := by
  have hd : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have hh := hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 0
    (show -1 < exp (-x) by linarith only [exp_pos (-x)]) (visible hx)
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero] at hh
  convert hd.mul (hh.comp x hd) using 1
  · rfl
  simp only [Function.comp_apply, decayRate]
  ring

private theorem work_deriv (hx : 0 < x) :
    HasDerivAt (fun y => y * phaseCapacity y) (intervalSlope x) x := by
  simpa only [intervalSlope, one_mul, mul_neg, sub_eq_add_neg] using!
    (hasDerivAt_id' x).mul (capacity_deriv hx)

private theorem slope_deriv (hx : 0 < x) :
    HasDerivAt intervalSlope ((x - 2) * decayRate x +
      x * exp (-x) ^ 2 / (1 - exp (-x) ^ 2)) x := by
  convert (capacity_deriv hx).sub ((hasDerivAt_id' x).mul (decay_deriv hx)) using 1
  · rfl
  ring

private theorem slope_falls : AntitoneOn intervalSlope (Ioc 0 (3 / 4)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (x - 2) * decayRate x +
    x * exp (-x) ^ 2 / (1 - exp (-x) ^ 2)) (convex_Ioc _ _)
    (fun x hx => (slope_deriv hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (slope_deriv (interior_subset hx).1).hasDerivWithinAt) ?_
  intro x hx
  obtain ⟨h0, h1⟩ := interior_subset hx
  have hv : 0 < 1 - exp (-x) ^ 2 := sub_pos.mpr (pow_lt_one₀ (exp_pos _).le
    (visible h0) (by decide))
  have hh : x / (1 - exp (-x) ^ 2) ≤ x + 1 / 2 := by
    rw [div_le_iff₀ hv]
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * x)) (sq_nonneg (exp (-x)))
    rw [sq (exp _), ← exp_add, ← exp_add,
      show 2 * x + (-x + -x) = 0 by ring, exp_zero, exp_add] at he
    linarith only [he]
  rw [mul_div_right_comm]
  have hh' : x / (1 - exp (-x) ^ 2) * exp (-x) ^ 2 ≤ (2 - x) * decayRate x :=
    mul_le_mul (hh.trans (by linarith)) (half_log_bounds h0).1 (sq_nonneg _) (by linarith)
  linarith only [hh']

private theorem slope_tail (hx : 3 / 4 ≤ x) : intervalSlope x ≤ 0 := by
  have h0 : 0 < x := by linarith
  have he : exp (-x) ≤ 1 / 2 := by
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (by linarith [log_two_lt_d9])
  have hv : exp (-x) ^ 2 ≤ 1 / 2 := by nlinarith [exp_pos (-x)]
  have hw : phaseCapacity x ≤ decayRate x - exp (-x) ^ 2 / 2 := by
    have hl := log_le_sub_one_of_pos (show 0 < 1 - exp (-x) ^ 2 by linarith)
    rw [show 1 - exp (-x) ^ 2 = (1 + exp (-x)) * (1 - exp (-x)) by ring,
      log_mul (by positivity) (sub_pos.mpr (visible h0)).ne'] at hl
    rw [phaseCapacity_eq, decayRate, log_div (by positivity) (sub_pos.mpr (visible h0)).ne']
    linarith only [hl]
  have hd : decayRate x ≤ 2 * exp (-x) ^ 2 := by
    refine (half_log_bounds h0).2.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (exp (-x)))]
  have hn := (sq_nonneg _).trans (half_log_bounds h0).1
  unfold intervalSlope
  linarith only [hw, hd, mul_le_mul_of_nonneg_right hx hn]

private theorem secant {u : ℝ} (hu : 0 < u) (hx : u < x) :
    ∃ y ∈ Ioo u x, x * phaseCapacity x - u * phaseCapacity u = intervalSlope y * (x - u) := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun z => z * phaseCapacity z) intervalSlope
    hx (fun z hz => (work_deriv (hu.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => work_deriv (hu.trans hz.1))
  exact ⟨y, hy, ((eq_div_iff (sub_pos.mpr hx).ne').mp he).symm⟩

/-- Every tangent on the concave part, clipped at time 3/4, is
an upper bound, including intervals of arbitrarily long duration. -/
theorem interval_tangent {u : ℝ} (hu : u ∈ Ioc 0 (3 / 4))
    (hx : 0 ≤ x) :
    x * phaseCapacity x ≤ u * phaseCapacity u + (min x (3 / 4) - u) * intervalSlope u := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4), intervalSlope]
    linarith only [mul_nonneg (sq_nonneg u) ((sq_nonneg _).trans (half_log_bounds hu.1).1)]
  have hm : x * phaseCapacity x ≤ min x (3 / 4) * phaseCapacity (min x (3 / 4)) := by
    rcases le_or_gt x (3 / 4) with he | he
    · rw [min_eq_left he]
    obtain ⟨y, hy, hy'⟩ := secant (by norm_num) he
    rw [min_eq_right he.le, ← sub_nonpos, hy']
    exact mul_nonpos_of_nonpos_of_nonneg (slope_tail hy.1.le) (sub_nonneg.mpr he.le)
  refine hm.trans ?_
  generalize hz : min x (3 / 4) = z
  have hv : z ∈ Ioc 0 (3 / 4) := hz ▸ ⟨lt_min hx (by norm_num), min_le_right _ _⟩
  rcases lt_trichotomy u z with h | rfl | h
  · obtain ⟨y, hy, he⟩ := secant hu.1 h
    have hs' := slope_falls hu ⟨hu.1.trans hy.1, hy.2.le.trans hv.2⟩ hy.1.le
    linarith only [he, mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr h.le)]
  · simp
  obtain ⟨y, hy, he⟩ := secant hv.1 h
  have hs' := slope_falls ⟨hv.1.trans hy.1, hy.2.le.trans hu.2⟩ hu hy.2.le
  linarith only [he, mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr h.le)]

end KrausFamily
