/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Inverse

/-!
# Savings in the separate resources

In the inverse law one can measure savings from `3√k` instead
of the nearby integer clock. This makes the coefficient for
the total number of extra wires exactly twice that for each
individual resource.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {e : ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (h : IntermediateBudget e)
include h

theorem resourceAtPremium_limit (r : ResourceCost R w) (hw : 0 < w) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtPremium k (e k) R) /
      savingsScale k (e k)) atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  have hl := resourceAtPremium_inverse h r hw
  have hu := hl.add (h.scale_tends.const_div_atTop (3 * w))
  rw [add_zero] at hu
  have hs := h.scale_tends.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hs] with k hk
    exact div_le_div_of_nonneg_right (sub_le_sub
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)) le_rfl) hk.le
  filter_upwards [hs] with k hk
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  have hh := mul_le_mul_of_nonneg_left (Real.real_sqrt_le_nat_sqrt_succ (a := k))
    (by positivity : 0 ≤ 3 * (w : ℝ))
  linarith

/-- Maximum saving in depth, with no restriction on the hardware. -/
theorem depthAtPremium_inverse :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) - depthAtPremium k (e k)) / savingsScale k (e k))
      atTop (𝓝 (3 / 14)) := by
  have r : ResourceCost (fun _ _ t => t) 1 := by simpa using ResourceCost.weighted 0 0 1
  have hh := resourceAtPremium_limit h r (by decide)
  simp only [Nat.cast_one, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_feasible h] with k hk
  rw [resourceAtPremium_depth hk]

/-- Minimum register size at the same gate budget. -/
theorem spare_inverse :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) - spare k (e k)) / savingsScale k (e k))
      atTop (𝓝 (3 / 14)) := by
  have r : ResourceCost (fun b _ _ => b) 1 := by simpa using ResourceCost.weighted 1 0 0
  have hh := resourceAtPremium_limit h r (by decide)
  simp only [Nat.cast_one, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_feasible h] with k hk
  rw [resourceAtPremium_spare hk]

/-- Control wires alone, allowing arbitrary depth and length. -/
theorem controls_inverse :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) - resourceAtPremium k (e k) (fun _ a _ => a)) /
      savingsScale k (e k)) atTop (𝓝 (3 / 14)) := by
  have r : ResourceCost (fun _ a _ => a) 1 := by simpa using ResourceCost.weighted 0 1 0
  simpa using resourceAtPremium_limit h r (by decide)

/-- A common bound on all three resources has the very same law. -/
theorem simultaneous_inverse :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtPremium k (e k) (fun b a t => max t (max a b))) /
      savingsScale k (e k)) atTop (𝓝 (3 / 14)) := by
  simpa using resourceAtPremium_limit h ResourceCost.maximum (by decide)

/-- Counting the controls and spare sites together doubles
the leading coefficient of the saving. -/
theorem wiresAtPremium_inverse :
    Tendsto (fun k : ℕ => (6 * √(k : ℝ) - wiresAtPremium k (e k)) /
      savingsScale k (e k)) atTop (𝓝 (3 / 7)) := by
  have r : ResourceCost (fun b a _ => b + a) 2 := by simpa using ResourceCost.weighted 1 1 0
  have hh := resourceAtPremium_limit h r (by decide)
  norm_num [resourceAtPremium_wires] at hh ⊢
  exact hh

end PauliReadout
