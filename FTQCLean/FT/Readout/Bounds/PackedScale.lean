/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Productive
import FTQCLean.FT.Noise.Reports.BinaryRate

/-!
# Clock scale for the longest one-error blocks

The rank is the integer parameter throughout. Both rank parities
are included in the limits. At any finite limiting ratio of the
deadline to the rank, tree growth consumes one rank's worth of
layers to leading order. The exact formula retains the smaller
logarithmic saving as well.
-/

open StabCode Filter Topology

noncomputable section

namespace PauliReadout.Saturated

variable {r t : ℕ} {T : ℕ → ℕ} {a : ℝ}

theorem length_tends : Tendsto packedLength atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop b] with r hr hb
  exact hb.trans (packed_parameters hr).rank_le

theorem length_real : Tendsto (fun r => (packedLength r : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp length_tends

theorem rank_small : Tendsto (fun r : ℕ => (r : ℝ) / packedLength r) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 64] with r hr
  have hp := packed_parameters (by omega : 4 ≤ r)
  have hn := hp.length
  have hh := (ClockScale.of_rank hp hr).square
  have := hp.weight
  have hw : r * r ≤ packedLength r := by rw [← sq]; omega
  have hr' : 0 < r := by omega
  have hn' : 0 < packedLength r := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hw

theorem weight_density :
    Tendsto (fun r => (packedWeight r : ℝ) / packedLength r) atTop (𝓝 (3 / 4)) := by
  have hl := (length_real.const_div_atTop 1).const_sub (3 / 4)
  have hu := (length_real.const_div_atTop 1).const_add (3 / 4)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hm (r : ℕ) (hr : 4 ≤ r) :
      3 / 4 - 1 / (packedLength r : ℝ) ≤ (packedWeight r : ℝ) / packedLength r ∧
      (packedWeight r : ℝ) / packedLength r ≤ 3 / 4 + 1 / (packedLength r : ℝ) := by
    have hp := packed_parameters hr
    have hn : 0 < packedLength r := lt_of_lt_of_le (by decide) hp.length
    have := hp.weight
    have h₁ : 3 * (packedLength r : ℝ) ≤ 4 * packedWeight r + 2 :=
      by exact_mod_cast (by omega : 3 * packedLength r ≤ 4 * packedWeight r + 2)
    have h₂ : 4 * (packedWeight r : ℝ) ≤ 3 * packedLength r + 1 :=
      by exact_mod_cast (by omega : 4 * packedWeight r ≤ 3 * packedLength r + 1)
    constructor <;> field_simp <;> linarith
  exact hl.squeeze' hu ((eventually_ge_atTop 4).mono fun r hr => (hm r hr).1)
    ((eventually_ge_atTop 4).mono fun r hr => (hm r hr).2)

private theorem small_log :
    Tendsto (fun i : ℕ => (Nat.clog 2 i : ℝ) / i) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' BinaryRate.clog_negligible
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.clog_mono_right _
    (Nat.le_succ _))) (by positivity)

/-- The first feasible depth has leading coefficient two. -/
theorem first_limit : Tendsto (fun r => (firstClock r : ℝ) / r) atTop (𝓝 2) := by
  have hl := (small_log.add (tendsto_natCast_atTop_atTop.const_div_atTop (3 : ℝ))).const_sub 2
  norm_num at hl
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 8] with r hr
    have hd := degree_bounds r
    have hc := Nat.clog_mono_right 2 hd.1
    have hh : 2 * r ≤ firstClock r + Nat.clog 2 r + 3 := by unfold firstClock growth; omega
    have h₁ : 2 * (r : ℝ) ≤ firstClock r + (Nat.clog 2 r : ℝ) + 3 := by exact_mod_cast hh
    have hr' : 0 < r := by omega
    field_simp
    linarith
  filter_upwards [eventually_ge_atTop 8] with r hr
  have := degree_bounds r
  have hr' : 0 < r := by omega
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (by unfold firstClock growth; omega : firstClock r ≤ 2 * r)

/-- A useful lower bound even when the deadline grows rapidly. -/
theorem productive_ge (hr : 8 ≤ r) (ht : firstClock r ≤ t) :
    packedDegree r ≤ productive r t ∧ t ≤ 2 * productive r t := by
  have hh := growth_half hr
  have hc := Nat.clog_mono_right 2 ((degree_bounds r).1.trans (hh.2.trans ht))
  unfold firstClock growth at hh ht
  unfold productive
  omega

theorem ticks_tend (ht : ∀ᶠ r in atTop, firstClock r ≤ T r) : Tendsto T atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht, eventually_ge_atTop 8, eventually_ge_atTop b] with r ht hr hb
  exact hb.trans ((growth_half hr).2.trans ht)

theorem productive_tends (ht : ∀ᶠ r in atTop, firstClock r ≤ T r) :
    Tendsto (fun r => (productive r (T r) : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (f := fun r => productive r (T r))
    (tendsto_atTop.2 fun b => ?_)
  filter_upwards [ht, eventually_ge_atTop 8, eventually_ge_atTop (b + 1)] with r ht hr hb
  have := degree_bounds r
  exact le_trans (by omega) (productive_ge hr ht).1

theorem productive_limit (ht : ∀ᶠ r in atTop, firstClock r ≤ T r)
    (ha : Tendsto (fun r => (T r : ℝ) / r) atTop (𝓝 a)) :
    Tendsto (fun r => (productive r (T r) : ℝ) / r) atTop (𝓝 (a - 1)) := by
  have hl := ha.sub_const 1
  have hu := (hl.add ((small_log.comp (ticks_tend ht)).mul ha)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ))
  rw [zero_mul, add_zero, add_zero] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have hh : (T r : ℝ) ≤ (productive r (T r) : ℝ) + r := by
      exact_mod_cast (by unfold productive; omega : T r ≤ productive r (T r) + r)
    field_simp
    linarith
  filter_upwards [ht, eventually_ge_atTop 8] with r hi hr
  have hT := (growth_half hr).2.trans hi
  have h₁ : 0 < r := by omega
  have h₂ : 0 < T r := by omega
  have hh : (productive r (T r) : ℝ) + r ≤ (T r : ℝ) + Nat.clog 2 (T r) + 2 := by
    exact_mod_cast (by unfold productive; omega :
      productive r (T r) + r ≤ T r + Nat.clog 2 (T r) + 2)
  simp only [Function.comp_apply]
  field_simp
  linarith

end PauliReadout.Saturated
