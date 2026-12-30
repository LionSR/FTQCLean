/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Surplus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial surcharges at a common absolute gate count

For `1/4 < α < 1/2` the extra `c k^α` gates have a sharp
return of `(3c²/14) k^(2α-1/2)` saved layers, spare sites
and controls simultaneously. Only one floor is taken, on
the entire budget.
-/

open Filter Real Topology StabCode.Work

namespace PauliReadout

/-- The same polynomial budget for every circuit. -/
noncomputable def powerGates (α c : ℝ) (k : ℕ) :=
  ⌊3 * (k : ℝ) + 32 / 3 * √(k : ℝ) + c * (k : ℝ) ^ α⌋₊

variable {α c : ℝ} (hl : 1 / 4 < α) (hu : α < 1 / 2) (hc : 0 < c)
include hl hu hc

theorem power_surplus : GateSurplus (fun k : ℕ => c * (k : ℝ) ^ α) := by
  have ht {β : ℝ} (hb : 0 < β) : Tendsto (fun k : ℕ => (k : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  constructor
  · apply ((ht (sub_pos.mpr hl)).const_mul_atTop hc).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have he : √√(k : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [he, Real.rpow_sub (by positivity : (0 : ℝ) < k), mul_div_assoc]
  apply ((ht (sub_pos.mpr hu)).const_div_atTop c).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.sqrt_eq_rpow, Real.rpow_sub (by positivity : (0 : ℝ) < k), div_div_eq_mul_div]

theorem powerGates_price :
    Tendsto (fun k : ℕ => ((powerGates α c k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))) /
      (c * (k : ℝ) ^ α)) atTop (𝓝 1) := by
  have ht := (power_surplus hl hu hc).unbounded
  have hh := (ht.const_div_atTop 1).const_sub 1
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
    unfold powerGates
    linarith only [Nat.lt_floor_add_one (3 * (k : ℝ) + 32 / 3 * √(k : ℝ) + c * (k : ℝ) ^ α)]
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_le_iff₀ hk, one_mul, powerGates]
  exact sub_le_iff_le_add'.mpr (Nat.floor_le (by positivity))

theorem resourceAtGates_power {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtGates k (powerGates α c k) R) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * (w : ℝ) * c ^ 2 / 14)) := by
  have hh := (resourceAtGates_inverse (power_surplus hl hu hc) r hw
    (powerGates_price hl hu hc)).mul_const (c ^ 2)
  rw [show 3 * (w : ℝ) / 14 * c ^ 2 = 3 * w * c ^ 2 / 14 by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.sqrt_eq_rpow, Real.rpow_sub (by positivity : (0 : ℝ) < k),
    mul_comm 2 α, Real.rpow_mul (by positivity : (0 : ℝ) ≤ k), Real.rpow_two, mul_pow]
  field_simp

theorem simultaneous_gates_power :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtGates k (powerGates α c k) (fun b a t => max t (max a b))) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * c ^ 2 / 14)) := by
  simpa using resourceAtGates_power hl hu hc ResourceCost.maximum (by decide)

theorem wires_gates_power :
    Tendsto (fun k : ℕ => (6 * √(k : ℝ) -
      resourceAtGates k (powerGates α c k) (fun b a _ => b + a)) /
      (k : ℝ) ^ (2 * α - 1 / 2)) atTop (𝓝 (3 * c ^ 2 / 7)) := by
  have r : ResourceCost (fun b a _ => b + a) 2 := by simpa using ResourceCost.weighted 1 1 0
  have hh := resourceAtGates_power hl hu hc r (by decide)
  norm_num at hh
  convert hh using 2
  ring

end PauliReadout
