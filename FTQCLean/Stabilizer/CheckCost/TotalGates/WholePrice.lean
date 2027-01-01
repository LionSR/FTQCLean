/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.WholeDemand

/-!
# Squaring the panel price at single-layer precision

The sixteenth root of the panel span is small on the scale
`√k/g` whenever `g³/k` stays bounded. Unlike a comparison
at a diverging second scale, this allows `g²/√k` to diverge
arbitrarily slowly.
-/

open Filter Real Topology StabCode.Work.CubicSurplus
open Symp.Checks.TripartiteLatin hiding first

namespace StabCode.Work.Whole

variable {g : ℕ → ℝ} {z : ℝ} (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))

private def rounding (k r : ℕ) := (reducedSpan k.sqrt r).sqrt.sqrt.sqrt.sqrt

private theorem size {k r : ℕ} (hr : 1 ≤ r) (hk : 65536 + 5500 * r ≤ k.sqrt) :
    (rounding k r : ℝ) ^ 3 ≤ √√(k : ℝ) := by
  have hh : rounding k r ^ 16 ≤ k :=
    ((sixteenth_le _).trans (Offset.reducedSpan_le hr hk)).trans
      ((Nat.mul_le_mul (by omega : 1 + 3 * r ≤ k.sqrt) (Nat.sub_le _ _)).trans
        (by rw [← sq]; exact Nat.sqrt_le' _))
  have hl : rounding k r ^ 3 ≤ rounding k r ^ 4 := by
    rcases Nat.eq_zero_or_pos (rounding k r) with h | h
    · simp [h]
    exact Nat.pow_le_pow_right h (by decide)
  apply (show (rounding k r : ℝ) ^ 3 ≤ (rounding k r : ℝ) ^ 4 by exact_mod_cast hl).trans
  rw [Real.le_sqrt (by positivity) (by positivity), Real.le_sqrt (by positivity) (by positivity),
    ← pow_mul, ← pow_mul]
  exact_mod_cast hh

variable (x : ℝ) (j : ℕ)
include h

private theorem small :
    Tendsto (fun k => (rounding k (cut g x j k) : ℝ) ^ 3 / √(k : ℝ)) atTop (𝓝 0) := by
  have hh := TotalGates.fourth_tends.const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun k => div_nonneg (by positivity) (by positivity)
  filter_upwards [room h x j, cut_pos h x j, eventually_gt_atTop 0] with k hk hr hu
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right (size (k := k) hr (by omega)) (by positivity)).trans_eq
    (Real.mul_self_sqrt (by positivity))

include hz

private theorem small_product :
    Tendsto (fun k => (rounding k (cut g x j k) : ℝ) * g k / √(k : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => ((rounding k (cut g x j k) : ℝ) * g k / √(k : ℝ)) ^ 3)
      atTop (𝓝 0) := by
    have ht := (small h x j).mul hz
    rw [zero_mul] at ht
    apply ht.congr
    intro k
    rw [second, div_pow, mul_pow, div_mul_div_comm, show √(k : ℝ) ^ 3 =
      √(k : ℝ) * k by rw [pow_succ', Real.sq_sqrt (by positivity)]]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hg
    exact ha.trans_le (by positivity)
  intro a ha
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos ha 3))] with k hk
  exact lt_of_not_ge fun hn => hk.not_ge (pow_le_pow_left₀ ha.le hn 3)

theorem overhead_small :
    Tendsto (fun k => overhead k (cut g x j k) * g k / √(k : ℝ)) atTop (𝓝 0) := by
  have hu := (cut_square h hz x j).div FastWindow.floor_ratio one_ne_zero
  have ht := ((h.below.const_mul 200).add ((small_product h hz x j).const_mul 60)).add
    ((hu.mul h.below).const_mul 3)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [div_div_div_cancel_right₀ (by positivity : √(k : ℝ) ≠ 0)]
  unfold overhead rounding
  ring

variable {q : ℕ → ℝ} (hq : Tendsto (fun k => q k * g k / √(k : ℝ)) atTop (𝓝 0))
include hq

private theorem linear (a : ℝ) :
    Tendsto (fun k => (a * cut g x j k + q k) * g k / √(k : ℝ))
      atTop (𝓝 (a * (3 / 14 * z))) := by
  have ht := ((cut_price h hz x j).const_mul a).add hq
  rw [add_zero] at ht
  exact ht.congr fun k => by ring

theorem relative (a : ℝ) :
    Tendsto (fun k => (a * cut g x j k + q k) / g k) atTop (𝓝 0) := by
  apply ((linear h hz x j hq a).div_atTop (first_large h)).congr'
  filter_upwards [eventually_gt_atTop 0, h.unbounded.eventually (eventually_gt_atTop 0)]
    with k hk hg
  unfold first
  field_simp

theorem price (a d : ℝ) :
    Tendsto (fun k => ((3 * g k + a * cut g x j k + q k) ^ 2 +
      d * (cut g x j k : ℝ) ^ 2 - 9 * g k ^ 2) / √(k : ℝ)) atTop (𝓝 (9 * a / 7 * z)) := by
  have ht := ((linear h hz x j hq a).mul ((relative h hz x j hq a).const_add 6)).add
    ((cut_square h hz x j).const_mul d)
  rw [show a * (3 / 14 * z) * (6 + 0) + d * 0 = 9 * a / 7 * z by ring] at ht
  apply ht.congr'
  filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hg
  field_simp
  ring

theorem fits {a : ℝ} (hx : 42 * x < 9 * a / 7 * z) :
    ∀ᶠ k in atTop, √(peakDemand k (cut g x 0 k) : ℝ) < 3 * g k + a * cut g x 0 k + q k := by
  have ht := (price h hz x 0 hq a 0).sub (demand h x 0)
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hx, excess_range h x 0,
    (relative h hz x 0 hq a).eventually_const_lt (by norm_num : (-3 : ℝ) < 0),
    h.unbounded.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k ht hi hr hg hk
  rw [lt_div_iff₀ hg] at hr
  rw [Nat.cast_zero, add_zero] at hi
  rw [zero_mul, add_zero] at ht
  apply (Real.sqrt_lt' (by linarith only [hr])).mpr
  have hp : ((peakDemand k (cut g x 0 k) : ℝ) - 9 * g k ^ 2) / √(k : ℝ) <
      ((3 * g k + a * cut g x 0 k + q k) ^ 2 - 9 * g k ^ 2) / √(k : ℝ) := by
    linarith only [hi.2, ht]
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hp)

theorem excludes {a : ℝ} (hx : 9 * a / 7 * z < 42 * x) :
    ∀ᶠ k in atTop, (3 * g k + a * cut g x 1 k + q k) ^ 2 + 7 * (cut g x 1 k : ℝ) ^ 2 <
      peakDemand k (cut g x 1 k) := by
  have ht := (price h hz x 1 hq a 7).sub (demand h x 1)
  rw [sub_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hx), excess_range h x 1,
    eventually_gt_atTop 0] with k ht hi hk
  rw [Nat.cast_one, add_sub_cancel_right] at hi
  apply (sub_lt_sub_iff_right (9 * g k ^ 2)).mp
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < √(k : ℝ))).mp
  linarith only [hi.1, ht]

end StabCode.Work.Whole
