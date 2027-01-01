/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Whole

/-!
# A whole-unit comparison in squared prices

Dividing the excess squared demand by `√k` keeps the effect
of one layer. The leading position term cancels against the
difference between `√k` and its floor in the reference cap.
-/

open Filter Real Topology StabCode.Work.CubicSurplus
open Symp.Checks.TripartiteLatin hiding first

namespace StabCode.Work.Whole

variable {g : ℕ → ℝ} {z : ℝ} (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))

/-- Saving beyond the continuous prediction, before rounding. -/
noncomputable def excess (g : ℕ → ℝ) (k r : ℕ) :=
  (r : ℝ) + center g k - (3 * k.sqrt + 1)

private theorem identity (g : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    let v := √(k : ℝ) - k.sqrt
    (peakDemand k r : ℝ) - 9 * g k ^ 2 + 63 * v ^ 2 + (56 + 42 * r) * v =
      42 * excess g k r * √(k : ℝ) := by
  have hp : first g k * √(k : ℝ) = g k ^ 2 := div_mul_cancel₀ _ (by positivity)
  dsimp only [peakDemand, excess, center]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.sqrt_le' k)]
  push_cast
  linarith only [hp, Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)]

variable (x : ℝ) (j : ℕ)
include h

theorem demand :
    Tendsto (fun k => ((peakDemand k (cut g x j k) : ℝ) - 9 * g k ^ 2) / √(k : ℝ) -
      42 * excess g k (cut g x j k)) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (119 : ℝ)).add ((cut_small h x j (first_small h).2.1).const_mul 42)
  norm_num at ht
  have hl := ht.neg
  rw [neg_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : 0 < √(k : ℝ) := by positivity
    have ha : 0 ≤ √(k : ℝ) - k.sqrt := sub_nonneg.mpr Real.nat_sqrt_le_real_sqrt
    have hb : √(k : ℝ) - k.sqrt ≤ 1 :=
      by linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := k)]
    have hc := identity g hk (cut g x j k)
    dsimp only at hc ⊢
    field_simp
    linarith only [hc, ha, hb, mul_nonneg (sub_nonneg.mpr hb) ha,
      sq_nonneg (√(k : ℝ) - k.sqrt), mul_nonneg (Nat.cast_nonneg (α := ℝ) (cut g x j k)) ha,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (cut g x j k))]

theorem excess_range :
    ∀ᶠ k in atTop, x + j - 1 < excess g k (cut g x j k) ∧
      excess g k (cut g x j k) ≤ x + j := by
  filter_upwards [rounded_range h x, cut_eq h x j] with k hk he
  have ht : (cut g x j k : ℝ) + roundedCap g x k = 3 * (k.sqrt : ℝ) + 1 + j := by exact_mod_cast he
  unfold excess
  constructor <;> linarith only [ht, hk.2.2.1, hk.2.2.2]

include hz

theorem cut_price :
    Tendsto (fun k => (cut g x j k : ℝ) * g k / √(k : ℝ)) atTop (𝓝 (3 / 14 * z)) := by
  apply ((cut_ratio h x j).mul hz).congr'
  filter_upwards [(first_large h).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with k hf hk
  rw [div_mul_eq_mul_div, div_eq_div_iff hf.ne' (by positivity), mul_assoc, scales]
  ac_rfl

theorem cut_square : Tendsto (fun k => (cut g x j k : ℝ) ^ 2 / √(k : ℝ)) atTop (𝓝 0) := by
  have ht := (cut_small h x j (first_small h).1).mul (cut_price h hz x j)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_mul_div_comm, sq]
  field_simp

end StabCode.Work.Whole
