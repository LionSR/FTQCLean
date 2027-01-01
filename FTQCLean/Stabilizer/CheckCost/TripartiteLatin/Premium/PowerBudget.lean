/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.InverseScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From a power-law surcharge to a saving in resources

For `1/4 < α < 1/2` a surcharge `c k^α` gives a saving
on the scale `c² k^(2α-1/2)`. Rounding the full budget down
to an integer does not change either coefficient.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Integer premium with a surcharge of exponent `α` and coefficient `c`. -/
noncomputable def powerBudget (α c : ℝ) (k : ℕ) :=
  ⌊23 / 3 * √(k : ℝ) + c * (k : ℝ) ^ α⌋₊

namespace PowerBudget

variable {α c : ℝ} (hl : 1 / 4 < α) (hu : α < 1 / 2) (hc : 0 < c)

private theorem unbounded {β : ℝ} (hb : 0 < β) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ β) atTop atTop :=
  (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop

include hl hc

theorem price :
    Tendsto (fun k => correction k (powerBudget α c k) / (k : ℝ) ^ α) atTop (𝓝 c) := by
  have h := ((unbounded (by linarith : 0 < α)).const_div_atTop 1).const_sub c
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hx : 0 < (k : ℝ) ^ α := by positivity
    rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
    unfold correction powerBudget
    linarith only [Nat.lt_floor_add_one (23 / 3 * √(k : ℝ) + c * (k : ℝ) ^ α)]
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [div_le_iff₀ (by positivity), correction, powerBudget]
  exact sub_le_iff_le_add'.mpr (Nat.floor_le (by positivity))

theorem scale :
    Tendsto (fun k => savingsScale k (powerBudget α c k) / (k : ℝ) ^ (2 * α - 1 / 2))
      atTop (𝓝 (c ^ 2)) := by
  apply ((price hl hc).pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [savingsScale, Real.sqrt_eq_rpow, Real.rpow_sub (by positivity : (0 : ℝ) < k),
    mul_comm 2 α, Real.rpow_mul (by positivity : (0 : ℝ) ≤ k), Real.rpow_two]
  field_simp

include hu

theorem intermediate : IntermediateBudget (powerBudget α c) := by
  constructor
  · apply ((price hl hc).pos_mul_atTop hc (unbounded (sub_pos.mpr hl))).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have he : √√(k : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [he, Real.rpow_sub (by positivity : (0 : ℝ) < k)]
    field_simp
  apply ((price hl hc).div_atTop (unbounded (sub_pos.mpr hu))).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.sqrt_eq_rpow, Real.rpow_sub (by positivity : (0 : ℝ) < k)]
  field_simp

end PowerBudget

end Symp.Checks.TripartiteLatin
