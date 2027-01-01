/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Cubic

/-!
# Changing the reference point of an extra gate budget

Changing `g` to an asymptotically equivalent surcharge `p`
preserves the second scale. It can still change the first
scale by more than one second-order unit. We keep that shift
explicit when comparing absolute and premium budgets.
-/

open Filter Real Topology

namespace StabCode.Work.CubicSurplus

variable {g p : ℕ → ℝ} (h : CubicSurplus g)
include h

theorem gateSurplus : GateSurplus g := by
  refine ⟨(Real.tendsto_sqrt_atTop.comp h.first_tends).congr' ?_, h.below⟩
  filter_upwards [h.positive] with k hk
  simp only [Function.comp_apply, first, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hk.le]

variable (hp : Tendsto (fun k => p k / g k) atTop (𝓝 1))
include hp

omit h in
theorem second_ratio :
    Tendsto (fun k => second p k / second g k) atTop (𝓝 1) := by
  have hh := hp.pow 3
  rw [one_pow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [second, second, div_pow, div_div_div_cancel_right₀ (by positivity)]

theorem equivalent : CubicSurplus p := by
  constructor
  · apply ((second_ratio hp).pos_mul_atTop zero_lt_one h.above).congr'
    filter_upwards [h.above.eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_cancel₀ _ hk.ne'
  have ht := hp.mul h.below
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [h.positive] with k hk
  exact div_mul_div_cancel₀ hk.ne'

omit hp in
theorem perturbation {c : ℝ} (hc : Tendsto (fun k => (p k - g k) / first g k) atTop (𝓝 c)) :
    Tendsto (fun k => p k / g k) atTop (𝓝 1) := by
  have ht := (hc.mul h.ratios.2.1).add_const 1
  rw [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [h.positive, h.first_tends.eventually (eventually_gt_atTop 0)] with k hk hf
  rw [div_mul_div_cancel₀ hf.ne', sub_div, div_self hk.ne', sub_add_cancel]

theorem first_shift {q : ℕ → ℝ} {c : ℝ} (hq : Tendsto (fun k => q k / g k) atTop (𝓝 1))
    (hc : Tendsto (fun k => (p k - q k) / first g k) atTop (𝓝 c)) :
    Tendsto (fun k => 3 / 14 * (first p k - first q k) / second g k) atTop (𝓝 (3 * c / 7)) := by
  have ht := (hc.mul (hp.add hq)).const_mul (3 / 14)
  rw [show 3 / 14 * (c * (1 + 1)) = 3 * c / 7 by ring] at ht
  apply ht.congr'
  filter_upwards [h.positive, eventually_gt_atTop 0] with k hk ht
  rw [← add_div, div_mul_div_comm, ← scales]
  unfold first
  field_simp
  ring

end StabCode.Work.CubicSurplus
