/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.InverseLimits
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PowerBudget

/-!
# Exact savings exponents for polynomial gate budgets

Among all lengths and schedules the best saving has exponent
`2α - 1/2` when the extra premium is `c k^α` and `1/4 < α < 1/2`.
The coefficient is `3c²/14` per unit of resource cost. This
holds for the common resource cap as well as the separate minima.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {α c : ℝ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (hl : 1 / 4 < α) (hu : α < 1 / 2) (hc : 0 < c)
include hl hu hc

theorem resourceAtPremium_power (r : ResourceCost R w) (hw : 0 < w) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtPremium k (powerBudget α c k) R) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * (w : ℝ) * c ^ 2 / 14)) := by
  have h := PowerBudget.intermediate hl hu hc
  have hh := (resourceAtPremium_limit h r hw).mul (PowerBudget.scale hl hc)
  rw [show 3 * (w : ℝ) / 14 * c ^ 2 = 3 * w * c ^ 2 / 14 by ring] at hh
  apply hh.congr'
  filter_upwards [h.scale_tends.eventually (eventually_gt_atTop 0)] with k hk
  rw [← mul_div_assoc, div_mul_cancel₀ _ hk.ne']

theorem depthAtPremium_power :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) - depthAtPremium k (powerBudget α c k)) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * c ^ 2 / 14)) := by
  have r : ResourceCost (fun _ _ t => t) 1 := by simpa using ResourceCost.weighted 0 0 1
  have h := resourceAtPremium_power hl hu hc r (by decide)
  simp only [Nat.cast_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_feasible (PowerBudget.intermediate hl hu hc)] with k hk
  rw [resourceAtPremium_depth hk]

/-- Minimum common cap on depth, controls and spare sites. -/
theorem simultaneous_power :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtPremium k (powerBudget α c k) (fun b a t => max t (max a b))) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * c ^ 2 / 14)) := by
  simpa using resourceAtPremium_power hl hu hc ResourceCost.maximum (by decide)

end PauliReadout
