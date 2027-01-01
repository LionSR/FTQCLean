/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Charge
import FTQCLean.Stabilizer.CheckCost.TotalGates.LocalPrice

/-!
# Inverting the optimal gate price to single-layer precision

Allow any resource cap whose integer quotient by the weight
stays within a bounded distance of the predicted cap. The price
estimates hold even if the budget jumps back and forth across
a rounding boundary at every payload.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

/-- The error of the linear gate estimate, in units of a layer.
The division by `w` is integer division, including for weighted costs. -/
noncomputable def priceError (b : Charge) (g : ℕ → ℝ)
    (R : ℕ → ℕ → ℕ → ℕ) (w : ℕ) (c : ℕ → ℕ) (k : ℕ) :=
  ((b.budget g k : ℝ) - b.price k (c k) R) * slope g k -
    (((c k / w : ℕ) : ℝ) - center g k)

variable (b : Charge) {g : ℕ → ℝ} {z : ℝ} {c : ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (r : ResourceCost R w) (hw : 0 < w) (hc : Near g (fun k => c k / w))

include h hz r hw hc

/-- Quoting just below the predicted correction allows the cap. -/
theorem feasible_quote {x : ℝ} (hx : x < b.lower z) :
    ∀ᶠ k in atTop, b.Feasible k (c k) R (b.budget (quote g (fun k => c k / w) x) k) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hx
  filter_upwards [b.bracket (hc.surplus h x) (hc.cubic h x hz) ha'
    (lt_add_one (b.upper z)), (hc.target h x).eventually (gt_mem_nhds ha)] with k hp ht
  apply fits r hw hp
  apply Nat.ceil_le.mpr
  exact sub_le_comm.mp ht.le

/-- A larger reduction than the upper correction rules the cap out. -/
theorem excluded_quote {y : ℝ} (hy : b.upper z < y) :
    ∀ᶠ k in atTop, ¬ b.Feasible k (c k) R (b.budget (quote g (fun k => c k / w) y) k) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hy
  filter_upwards [b.bracket (hc.surplus h y) (hc.cubic h y hz)
    (sub_one_lt (b.lower z)) ha, (hc.target h y).eventually_const_lt ha'] with k hp ht
  apply excludes r hw hp
  exact Nat.lt_ceil.mpr (lt_sub_comm.mp ht)

theorem price_bounds : Band (b.priceError g R w c) (b.lower z) (b.upper z) := by
  constructor
  · intro a ha
    obtain ⟨x, hx, hx'⟩ := exists_between ha
    filter_upwards [b.feasible_quote h hz r hw hc hx', slope_pos h,
      (hc.rounded_shift h x b.base_nonneg).eventually_const_lt hx] with k hf hp ht
    refine ht.trans_le (sub_le_sub_right ?_ _)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left
      (Nat.cast_le.mpr ((price_iff hf).mpr hf)) _) hp.le
  intro a ha
  obtain ⟨x, hx, hx'⟩ := exists_between ha
  filter_upwards [b.excluded_quote h hz r hw hc hx, slope_pos h,
    b.feasible_quote h hz r hw hc (sub_one_lt (b.lower z)),
    (hc.rounded_shift h x b.base_nonneg).eventually (gt_mem_nhds hx')] with k hn hp hf ht
  refine lt_of_le_of_lt (sub_le_sub_right ?_ _) ht
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (Nat.cast_le.mpr (lt_of_not_ge (fun hle => hn ((price_iff hf).mp hle))).le) _) hp.le

omit hz in
theorem price_limit (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (b.priceError g R w c) atTop (𝓝 0) := by
  have ht := b.price_bounds h hzero r hw hc
  have hl : b.lower 0 = 0 := by cases b <;> simp [lower]
  have hu : b.upper 0 = 0 := by cases b <;> simp [upper]
  rw [hl, hu] at ht
  exact tendsto_order.mpr ht

end Charge

end PauliReadout.Whole
