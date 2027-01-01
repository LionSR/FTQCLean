/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Renyi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Capacity and variance of a phase bit

We use natural logs. The binary relative entropy from the fair coin is
`log 2 - h(p)`, the usual dephasing capacity in nats. Twice this quantity
bounds the information variance via the squared visibility.
-/

open Real

namespace KrausFamily

variable {p : ℝ}

/-- Information of a phase bit relative to a fair coin. -/
noncomputable def phaseInfo (p : ℝ) : ℝ :=
  (1 - p) * log (2 * (1 - p)) + p * log (2 * p)

/-- Variance of the information density. -/
noncomputable def phaseVariance (p : ℝ) : ℝ :=
  (1 - p) * p * (log (2 * (1 - p)) - log (2 * p)) ^ 2

private theorem tangent_log {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * (y - log (2 * x)) ≤ exp y / 2 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, sub_zero]
    positivity
  have h := log_le_sub_one_of_pos (div_pos (exp_pos y) (show 0 < 2 * x by positivity))
  rw [log_div (exp_pos y).ne' (by positivity), log_exp] at h
  refine (mul_le_mul_of_nonneg_left h hx.le).trans_eq ?_
  field_simp

/-- Binary Pinsker inequality at the fair coin. -/
theorem visibility_le_info (hp : 0 ≤ p) (hq : p ≤ 1) : (1 - 2 * p) ^ 2 ≤ 2 * phaseInfo p := by
  let a := 1 - 2 * p
  have hx := tangent_log (sub_nonneg.mpr hq) (a - a ^ 2 / 2)
  have hy := tangent_log hp (-a - a ^ 2 / 2)
  rw [exp_sub] at hx hy
  have hc := cosh_le_exp_half_sq a
  rw [cosh_eq] at hc
  have hs : exp a / exp (a ^ 2 / 2) + exp (-a) / exp (a ^ 2 / 2) ≤ 2 := by
    rw [← add_div, div_le_iff₀ (exp_pos _)]
    linarith only [hc]
  unfold phaseInfo
  unfold a at hx hy hs
  linarith only [hx, hy, hs]

private theorem info_term {x : ℝ} (hx : 0 ≤ x) : x * log (2 * x) ≤ x * (2 * x - 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hx.le

theorem info_le_visibility (hp : 0 ≤ p) (hq : p ≤ 1) : phaseInfo p ≤ (1 - 2 * p) ^ 2 := by
  refine (add_le_add (info_term (sub_nonneg.mpr hq)) (info_term hp)).trans_eq ?_
  ring

/-- The upper bound on the variance is asymptotically tight at the fair coin. -/
theorem variance_le_visibility (hp : 0 ≤ p) (hq : p ≤ 1 / 2) :
    phaseVariance p ≤ (1 - 2 * p) ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [phaseVariance]
  let u := log (2 * (1 - p))
  let v := log (2 * p)
  have hu : exp u = 2 * (1 - p) := exp_log (by linarith)
  have hv : exp v = 2 * p := exp_log (by positivity)
  have h : 0 ≤ u - v := sub_nonneg.mpr (log_le_log (by positivity) (by linarith))
  have hs := mul_le_mul_of_nonneg_left
    (self_le_sinh_iff.mpr (show 0 ≤ (u - v) / 2 by positivity))
    (exp_pos ((u + v) / 2)).le
  rw [sinh_eq, ← mul_div_assoc _ (exp _ - exp _), mul_sub, ← exp_add, ← exp_add,
    show (u + v) / 2 + (u - v) / 2 = u by ring,
    show (u + v) / 2 + -((u - v) / 2) = v by ring, hu, hv] at hs
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq (exp _), ← exp_add, show (u + v) / 2 + (u + v) / 2 = u + v by ring,
    exp_add, hu, hv] at hs'
  change (1 - p) * p * (u - v) ^ 2 ≤ _
  linarith only [hs']

end KrausFamily
