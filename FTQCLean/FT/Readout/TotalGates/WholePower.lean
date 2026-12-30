/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholeMean
import FTQCLean.FT.Readout.TotalGates.CubicPower

/-!
# Exact sizing at polynomial surcharges

For `1/4 < α < 1/3` the same rounded formula gives the exact
individual and simultaneous optima on a set of density one.
At `α = 1/3` the number of additional layers saved at fixed
total has a nontrivial whole-unit transition.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical
open Symp.Checks.TripartiteLatin (powerBudget)

variable {α c : ℝ} (hl : 1 / 4 < α) (hu : α < 1 / 3) (hc : 0 < c)

include hl in
theorem power_first :
    first (fun k : ℕ => c * (k : ℝ) ^ α) = fun k : ℕ => c ^ 2 * (k : ℝ) ^ (2 * α - 1 / 2) := by
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [first, Nat.cast_zero, Real.sqrt_zero, div_zero,
      Real.zero_rpow (by linarith : 2 * α - 1 / 2 ≠ 0), mul_zero]
  rw [first, mul_pow, ← Real.rpow_mul_natCast (by positivity), Real.rpow_sub (by positivity),
    Real.sqrt_eq_rpow, ← mul_div_assoc]
  push_cast
  rw [mul_comm α]

include hl in
theorem slow_power (hh : α < 1 / 2) : Slow (first (fun k : ℕ => c * (k : ℝ) ^ α)) := by
  rw [power_first hl]
  simpa only [zero_add] using
    (slow_pow (β := 2 * α - 1 / 2) (by linarith) (by linarith)).affine 0 (c ^ 2)

include hl in
theorem power_cap (k : ℕ) :
    roundedCap (fun k : ℕ => c * (k : ℝ) ^ α) 0 k =
      ⌈3 * √(k : ℝ) + 7 / 3 - 3 * c ^ 2 / 14 * (k : ℝ) ^ (2 * α - 1 / 2)⌉₊ := by
  rw [roundedCap, sub_zero, center, power_first hl]
  congr 1
  ring

include hu in
theorem power_zero :
    Tendsto (second (fun k : ℕ => c * (k : ℝ) ^ α)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1 - 3 * α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 3 * α)).comp tendsto_natCast_atTop_atTop
  have hh := ht.const_mul (c ^ 3)
  rw [mul_zero, show -(1 - 3 * α) = 3 * α - 1 by ring] at hh
  exact hh.congr' (power_unit.mono fun _ he => he.symm)

include hl hu hc in
theorem power_match :
    Tendsto (fraction (Match (fun k : ℕ => c * (k : ℝ) ^ α))) atTop (𝓝 1) :=
  match_density (power_surplus hl (by linarith) hc) (slow_power hl (by linarith)) (power_zero hu)

include hl hu hc in
theorem power_mean {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w) :
    let base := fun k : ℕ => 3 * √(k : ℝ) - 3 * c ^ 2 / 14 * (k : ℝ) ^ (2 * α - 1 / 2)
    Tendsto (UniformMean.avg (fun k => (resourceAtPremium k (powerBudget α c k) R : ℝ) / w -
      base k)) atTop (𝓝 (17 / 6)) ∧
    Tendsto (UniformMean.avg (fun k => (resourceAtGates k (powerGates α c k) R : ℝ) / w -
      base k)) atTop (𝓝 (17 / 6)) := by
  intro base
  have h := power_surplus hl (by linarith) hc
  have hs := slow_power (c := c) hl (by linarith)
  have hp := premium_measure h (power_zero hu) r hw
  have ht := total_measure h (power_zero hu) r hw
  simp only [mul_zero] at hp ht
  have hh := And.intro (hp.constant_term h hs) (ht.constant_term h hs)
  simp only [power_first hl, ← mul_assoc, show 3 / 14 * c ^ 2 = 3 * c ^ 2 / 14 by ring] at hh
  exact hh

theorem cube_limit :
    Tendsto (second (fun k : ℕ => c * (k : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 (c ^ 3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [power_unit (c := c) (α := 1 / 3)] with k he
  rw [he]
  norm_num

include hc in
theorem cube_frequency (d : ℕ) :
    Band (fraction (Beats (fun k : ℕ => c * (k : ℝ) ^ (1 / 3 : ℝ)) (d + 1)))
      (clip (27 / 686 * c ^ 3 - d)) (clip (99 / 686 * c ^ 3 - d)) :=
  beats_test.frequency
    (power_surplus (by norm_num) (by norm_num) hc) cube_limit
    (slow_power (by norm_num) (by norm_num))

/-- The fraction of payloads with a simultaneous gain of a whole unit. -/
theorem one_frequency :
    Band (fraction (Beats (fun k : ℕ => (k : ℝ) ^ (1 / 3 : ℝ)) 1))
      (27 / 686) (99 / 686) := by
  have hh := cube_frequency (c := 1) (by norm_num) 0
  norm_num [clip, min_def, max_def] at hh
  exact hh

/-- A total allowance at the cube root eventually ties or beats the
premium. A simultaneous gain of two is eventually impossible. -/
theorem one_range :
    let g := fun k : ℕ => (k : ℝ) ^ (1 / 3 : ℝ)
    ∀ᶠ k in atTop, Beats g 0 k ∧ ¬ Beats g 2 k := by
  have h := power_surplus (α := 1 / 3) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  have hl := GainTest.eventually_of_lt h cube_limit (d := 0) beats_test (by norm_num)
  have hu := GainTest.eventually_not_of_gt h cube_limit (d := 1) beats_test (by norm_num)
  simpa only [one_mul] using hl.and hu

/-- Tripling the cube-root surcharge guarantees a simultaneous gain. -/
theorem three_gain :
    ∀ᶠ k in atTop, Beats (fun k : ℕ => 3 * (k : ℝ) ^ (1 / 3 : ℝ)) 1 k :=
  beats_test.eventually_of_lt
    (power_surplus (by norm_num) (by norm_num) (by norm_num)) cube_limit (by norm_num)

end PauliReadout.Whole
