/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.CubicMinimum
import FTQCLean.FT.Readout.TotalGates.CubicPower
import FTQCLean.FT.Readout.TotalGates.CubicWitness

/-!
# Savings at surcharge `k^(3/8)`

The reference budgets at squares with root `t` obey `G = 3k + 3t + e`.
The last two tests reduce the total budget further, by rounding
`k^(1/4)/12` up to the next gate.
-/

open PauliReadout PauliReadout.Cubic Symp.Checks.TripartiteLatin StabCode.Work
open Filter Real Topology Asymptotics

namespace CubicReadoutTests

/-- Optimizing only depth against a simultaneous requirement. -/
example :
    (fun k => (resourceAtPremium k (powerBudget (3 / 8) 1 k) (fun _ _ t => t) : ℝ) -
      resourceAtGates k (powerGates (3 / 8) 1 k) (fun b a t => max t (max a b)))
      =Θ[atTop] fun k : ℕ => (k : ℝ) ^ (1 / 8 : ℝ) := by
  have hr : ResourceCost (fun _ _ t => t) 1 := by simpa using ResourceCost.weighted 0 0 1
  have h := power_theta (α := 3 / 8) (c := 1) (by norm_num) (by norm_num) (by norm_num) hr
    (by decide) ResourceCost.maximum (by decide)
  norm_num at h
  exact h

/-- Equal whole gates above the two true minima, at the point
where the fourth-root baseline could still affect the coefficient. -/
example :
    let d := fun k : ℕ => ⌈(k : ℝ) ^ (3 / 8 : ℝ)⌉₊
    let R := fun b a t : ℕ => max t (max a b)
    extraGap d R R 1 1 =Θ[atTop] (fun k => (d k : ℝ) ^ 3 / k) := by
  intro d R
  let g (k : ℕ) := (k : ℝ) ^ (3 / 8 : ℝ)
  have h : CubicSurplus g := by
    simpa only [one_mul] using power (α := 3 / 8) (c := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hr : Tendsto (fun k => ((d k : ℝ) - g k) / CubicSurplus.first g k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.first_tends.const_div_atTop 1) ?_ ?_
    · filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
      exact div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hk.le
    filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
    apply div_le_div_of_nonneg_right _ hk.le
    exact sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one (show 0 ≤ g k by unfold g; positivity)).le
  apply extra_cubic (h.equivalent (h.perturbation hr)) ResourceCost.maximum (by decide)
    ResourceCost.maximum (by decide)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [CubicSurplus.first, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ g k by unfold g; positivity) (Nat.le_ceil _) 2)
  unfold g
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem square {a b d e G t : ℕ}
    (hs : a + d ≤ b + 1) (hb : 1 ≤ b) (hk : 65536 + 5500 * max a b ≤ t)
    (hf : unequalPrice (t ^ 2) (t - offset t 1) (1 - 3 * offset t 1) ≤ e)
    (hg : 3 * t ^ 2 + (3 * t + 1 - b) +
      unequalPrice (t ^ 2) (t - offset t b) (b - 3 * offset t b) ≤ G)
    (hp : 7 * a ^ 2 + (3 * e + 40 + 9 * a + shiftCost t a - 23 * t) ^ 2 < (56 + 42 * a) * t) :
    Advantage (t ^ 2) e G d := by
  have ht : (t ^ 2).sqrt = t := by rw [sq, Nat.sqrt_eq]
  apply Advantage.of_prices hs hb
  · rwa [ht]
  · rwa [panelPrice, ht]
  · rwa [panelGates, panelPrice, ht]
  rw [peakDemand, ht, Nat.sub_self, mul_zero, zero_add]
  exact hp

example : Advantage ((10 ^ 8) ^ 2) 767666666 30000001067666666 3 := by
  apply square (t := 10 ^ 8) (a := 2170) (b := 2172) <;> decide +kernel

example : Advantage ((10 ^ 12) ^ 2) 7667666666666 3000000000010667666666666 39 := by
  apply square (t := 10 ^ 12) (a := 214561) (b := 214599) <;> decide +kernel

example : Advantage ((10 ^ 16) ^ 2) 76667666666666666 300000000000000106667666666666666 394 := by
  apply square (t := 10 ^ 16) (a := 21431326) (b := 21431719) <;> decide +kernel

example : Advantage ((10 ^ 24) ^ 2) 7666667666666666666666666
    3000000000000000000000010666667666666666666666666 39358 := by
  apply square (t := 10 ^ 24) (a := 214285989796) (b := 214286029153) <;> decide +kernel

/-- 83,334 gates removed from the total budget. -/
example : Advantage ((10 ^ 12) ^ 2) 7667666666666 3000000000010667666583332 3 := by
  apply square (t := 10 ^ 12) (a := 214561) (b := 214563) <;> decide +kernel

/-- 83,333,333,334 gates removed from the total budget. -/
example : Advantage ((10 ^ 24) ^ 2) 7666667666666666666666666
    3000000000000000000000010666667666666583333333332 3644 := by
  apply square (t := 10 ^ 24) (a := 214285989796) (b := 214285993439) <;> decide +kernel

end CubicReadoutTests
