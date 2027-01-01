/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.HardwareEnvelope
import FTQCLean.FT.Readout.Bounds.PackedCurve

/-!
# Optimal depth at prescribed hardware densities

The inverse of the simultaneous budget curve, including the
sublinear case. Width and gates above the unavoidable data work
compete as two separate constraints. All limits are over both
parities of saturated blocks with rank tending to infinity.
-/

open Filter Topology StabCode

noncomputable section

namespace PauliReadout.Saturated

variable {b : ℕ → ℕ} {s : ℝ}

private def baseWork (b : ℕ → ℕ) (r : ℕ) :=
  max (firstClock r * b r) (r * b r + packedWeight r)

private theorem work_limit
    (hs : Tendsto (fun r : ℕ => (r : ℝ) * b r / packedLength r) atTop (𝓝 s)) :
    Tendsto (fun r => (baseWork b r : ℝ) / packedLength r) atTop
      (𝓝 (max (2 * s) (s + 3 / 4))) := by
  refine ((first_limit.mul hs).max (hs.add weight_density)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold baseWork
  push_cast
  rw [← max_div_div_right (by positivity), add_div]
  congr 1
  field_simp

private theorem delay_limit (T : ℕ → ℕ) (ht : Tendsto T atTop atTop) :
    Tendsto (fun r => 1 + (Nat.clog 2 (T r + 1) : ℝ) / T r + 3 / (T r : ℝ)) atTop
      (𝓝 1) := by
  have hh := ((BinaryRate.clog_negligible.comp ht).const_add 1).add
    ((tendsto_natCast_atTop_atTop.comp ht).const_div_atTop (3 : ℝ))
  simpa only [Function.comp_def, add_zero] using hh

/-- **All finite hardware densities**, including zero. If the
number of copies per row stays bounded, the integer number of
copies itself matters. The result still gives its exact leading
price without passing to a subsequence. -/
theorem hardware_curve (hb : ∀ᶠ r in atTop, 0 < b r)
    (hs : Tendsto (fun r : ℕ => (r : ℝ) * b r / packedLength r) atTop (𝓝 s)) :
    Tendsto (fun r => (layersAt r (packedWeight r) (b r) : ℝ) * b r / packedLength r)
      atTop (𝓝 (max (2 * s) (s + 3 / 4))) := by
  let T := fun r => layersAt r (packedWeight r) (b r)
  have ht : ∀ᶠ r in atTop, firstClock r ≤ T r := by
    filter_upwards [eventually_ge_atTop 8, hb] with r hr hh
    exact ((layersAt_iff (packed_parameters (by omega : 4 ≤ r)) hr hh).mp le_rfl).1
  have hd := delay_limit T (ticks_tend ht)
  have hw := work_limit hs
  have hl := hw.div hd one_ne_zero
  rw [div_one] at hl
  have hu := hw.add (hs.mul (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)))
  rw [mul_zero, add_zero] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 8, hb, ht] with r hr hh ht
    have hp := packed_parameters (by omega : 4 ≤ r)
    have hn : 0 < packedLength r := lt_of_lt_of_le (by decide) hp.length
    have hT : 0 < T r := (show 0 < r by omega).trans_le ((growth_half hr).2.trans ht)
    have hi : (baseWork b r : ℝ) ≤ ((T r : ℝ) + Nat.clog 2 (T r + 1) + 3) * b r := by
      exact_mod_cast (layer_work hp hr hh).2
    change (baseWork b r : ℝ) / packedLength r / _ ≤ (T r : ℝ) * b r / packedLength r
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [hi, mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (T r) (α := ℝ))]
  filter_upwards [eventually_ge_atTop 8, hb] with r hr hh
  have hp := packed_parameters (by omega : 4 ≤ r)
  have hr' : 0 < r := by omega
  have hn : 0 < packedLength r := lt_of_lt_of_le (by decide) hp.length
  have hi : (T r : ℝ) * b r ≤ (baseWork b r : ℝ) + b r := by
    exact_mod_cast (layer_work hp hr hh).1
  change (T r : ℝ) * b r / packedLength r ≤ _ + _
  field_simp
  nlinarith only [hi, mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg r (α := ℝ))]

/-- The inverse hyperbola has a flat part. Once both resources
reach three quarters of a data register, the leading cost of
time can no longer be reduced. -/
theorem hardware_linear (hb : ∀ᶠ r in atTop, 0 < b r) (hp : 0 < s)
    (hs : Tendsto (fun r : ℕ => (r : ℝ) * b r / packedLength r) atTop (𝓝 s)) :
    Tendsto (fun r => (layersAt r (packedWeight r) (b r) : ℝ) / r)
      atTop (𝓝 (max 2 (1 + 3 / (4 * s)))) := by
  have hh := (hardware_curve hb hs).div hs hp.ne'
  have he : max (2 * s) (s + 3 / 4) / s = max 2 (1 + 3 / (4 * s)) := by
    rw [← max_div_div_right hp.le, mul_div_cancel_right₀ _ hp.ne',
      add_div, div_self hp.ne', div_div]
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 4, hb] with r hr hb
  have hn := (packed_parameters hr).length
  have hn' : 0 < packedLength r := by omega
  have hr' : 0 < r := by omega
  simp only [Pi.div_apply]
  field_simp

private theorem purchasable {r A X w : ℕ} (hr : 0 < r) :
    r * affordable r w A (r * w + X) ≤ min A (r + X) ∧
      min A (r + X) ≤ r * affordable r w A (r * w + X) + r := by
  have he : (r * w + X) / r = w + X / r := by
    rw [Nat.mul_add_div hr]
  have ha := Nat.div_add_mod A r
  have hx := Nat.div_add_mod X r
  have ha' := Nat.mod_lt A hr
  have hx' := Nat.mod_lt X hr
  unfold affordable
  rw [he, Nat.add_sub_cancel_left, mul_min_of_nonneg _ _ (Nat.zero_le _),
    Nat.mul_add, mul_one]
  omega

variable {A X : ℕ → ℕ} {u v : ℝ}

/-- Per-check integer rounding has negligible cost as a fraction
of the data. The two hardware budgets may have different scales. -/
theorem bought_limit
    (ha : Tendsto (fun r => (A r : ℝ) / packedLength r) atTop (𝓝 u))
    (hx : Tendsto (fun r => (X r : ℝ) / packedLength r) atTop (𝓝 v)) :
    Tendsto (fun r : ℕ => (r : ℝ) * affordable r (packedWeight r) (A r)
      (r * packedWeight r + X r) / packedLength r) atTop (𝓝 (min u v)) := by
  have hm := ha.min (rank_small.add hx)
  rw [zero_add] at hm
  have hl := hm.sub rank_small
  rw [sub_zero] at hl
  refine hl.squeeze' hm ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← add_div, min_div_div_right (by positivity), ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    exact_mod_cast (purchasable (A := A r) (w := packedWeight r) (X := X r) hr).2
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← add_div, min_div_div_right (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (purchasable (A := A r) (w := packedWeight r) (X := X r) hr).1

/-- **Both caps at once.** Here `X` is the gate allowance in
excess of the unavoidable `rw` data interactions. `T` is any
sequence giving the exact inverse at all sufficiently large ranks. -/
theorem fastest_limit {T : ℕ → ℕ}
    (ha : Tendsto (fun r => (A r : ℝ) / packedLength r) atTop (𝓝 u))
    (hx : Tendsto (fun r => (X r : ℝ) / packedLength r) atTop (𝓝 v))
    (hp : 0 < min u v)
    (ht : ∀ᶠ r in atTop, fastestWith r (packedWeight r) (A r)
      (r * packedWeight r + X r) = some (T r)) :
    Tendsto (fun r => (T r : ℝ) / r) atTop (𝓝 (max 2 (1 + 3 / (4 * min u v)))) := by
  have hs := bought_limit ha hx
  have hb := hs.eventually (lt_mem_nhds hp)
  refine (hardware_linear ?_ hp hs).congr' ?_
  · filter_upwards [hb] with r hr
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_div] at hr
    exact lt_irrefl _ hr
  filter_upwards [ht] with r hr
  unfold fastestWith at hr
  split at hr
  · rw [Option.some.inj hr]
  contradiction

end PauliReadout.Saturated
