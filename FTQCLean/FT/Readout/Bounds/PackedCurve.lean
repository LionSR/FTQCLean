/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PackedScale

/-!
# Exact leading prices as a function of the readout deadline

Let `n` be the largest block at rank `r`. If the deadline scales
as `a r` with `a ≥ 2`, both optimal control width and optimal gate
count above the data work scale as `3 n / (4 (a-1))`. The limit
includes the fastest possible clock. The effective-clock version
also covers growing multipliers up to sublinear deadlines.
-/

open Filter Topology StabCode

noncomputable section

namespace PauliReadout.Saturated

def width (r t : ℕ) := leastControls (packedLength r) (packedLength r - r) t

def extra (r t : ℕ) :=
  leastGatesAt (packedLength r) (packedLength r - r) t - r * packedWeight r

variable {n e w c r t : ℕ} {T : ℕ → ℕ} {a : ℝ}

private theorem squeeze_row (hn : 0 < n) (he : 2 < e) (hc : 0 < c)
    (hl : (e - 2) * (c - 1) ≤ w) (hu : w ≤ (e + 1) * c) :
    ((w : ℝ) / n) / (1 + 1 / (e : ℝ)) ≤ (e : ℝ) * c / n ∧
      (e : ℝ) * c / n ≤ ((w : ℝ) / n) / (1 - 2 / (e : ℝ)) + (e : ℝ) / n := by
  have he' : 2 < (e : ℝ) := by exact_mod_cast he
  have h₁ : ((e : ℝ) - 2) * ((c : ℝ) - 1) ≤ w := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_one (R := ℝ), ← Nat.cast_sub he.le,
      ← Nat.cast_sub hc]
    exact_mod_cast hl
  have h₂ : (w : ℝ) ≤ (e + 1 : ℝ) * c := by exact_mod_cast hu
  constructor
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have hh : 0 < 1 - 2 / (e : ℝ) := by field_simp; linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ hh]
  field_simp
  linarith

theorem width_eq (hr : 16 ≤ r) (ht : firstClock r ≤ t) :
    width r t = r * copiesNeeded (packedWeight r) t :=
  (exact_prices (packed_parameters (by omega)) hr ht).1

theorem extra_eq (hr : 16 ≤ r) (ht : firstClock r ≤ t) :
    extra r t + r = width r t := by
  unfold extra
  rw [(exact_prices (packed_parameters (by omega)) hr ht).2, width_eq hr ht]
  change r * (packedWeight r + (copiesNeeded (packedWeight r) t - 1)) -
    r * packedWeight r + r = _
  rw [mul_add, Nat.add_sub_cancel_left, ← Nat.mul_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (copies_pos _ _)]

/-- **Uniform scaling.** The deadline can vary freely up to
`o(n)`, with no limiting ratio to the rank required. -/
theorem effective_curve (ht : ∀ᶠ r in atTop, firstClock r ≤ T r)
    (hs : Tendsto (fun r => (T r : ℝ) / packedLength r) atTop (𝓝 0)) :
    Tendsto (fun r => (productive r (T r) : ℝ) * width r (T r) /
      ((r : ℝ) * packedLength r)) atTop (𝓝 (3 / 4)) ∧
    Tendsto (fun r => (productive r (T r) : ℝ) * extra r (T r) /
      ((r : ℝ) * packedLength r)) atTop (𝓝 (3 / 4)) := by
  have he := productive_tends ht
  have hz : Tendsto (fun r => (productive r (T r) : ℝ) / packedLength r) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hs (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun _ => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
  have hl := weight_density.div ((he.const_div_atTop 1).const_add 1) (by norm_num)
  have hu := (weight_density.div ((he.const_div_atTop 2).const_sub 1) (by norm_num)).add hz
  simp only [add_zero, sub_zero, div_one] at hl hu
  have hc : Tendsto (fun r => (productive r (T r) : ℝ) *
      copiesNeeded (packedWeight r) (T r) / packedLength r) atTop (𝓝 (3 / 4)) := by
    have hm := fun (r : ℕ) (hr : 16 ≤ r) (ht' : firstClock r ≤ T r) => by
      have hp := packed_parameters (show 4 ≤ r by omega)
      have hn : 0 < packedLength r := lt_of_lt_of_le (by decide) hp.length
      have hd : 2 < productive r (T r) := by
        have := degree_bounds r
        have := (productive_ge (by omega) ht').1
        omega
      exact squeeze_row hn hd (copies_pos (packedWeight r) (T r))
        (productive_bound hp (by omega) ht').1 (productive_bound hp (by omega) ht').2
    refine hl.squeeze' hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 16, ht] with r hr ht' using (hm r hr ht').1
    filter_upwards [eventually_ge_atTop 16, ht] with r hr ht' using (hm r hr ht').2
  have hw : Tendsto (fun r => (productive r (T r) : ℝ) * width r (T r) /
      ((r : ℝ) * packedLength r)) atTop (𝓝 (3 / 4)) := by
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 16, ht] with r hr ht'
    have hr' : 0 < r := by omega
    rw [width_eq hr ht', Nat.cast_mul]
    field_simp
  have hg := hw.sub hz
  rw [sub_zero] at hg
  refine ⟨hw, hg.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 16, ht] with r hr ht'
  have hr' : 0 < r := by omega
  have hn := (packed_parameters (by omega : 4 ≤ r)).length
  have hn' : 0 < packedLength r := by omega
  rw [← extra_eq hr ht', Nat.cast_add]
  field_simp
  ring

/-- **Width and marginal gate cost at every finite time
multiplier.** At the fastest clock both leading prices are three
quarters of the block length. -/
theorem curve (ht : ∀ᶠ r in atTop, firstClock r ≤ T r)
    (ha : Tendsto (fun r => (T r : ℝ) / r) atTop (𝓝 a)) :
    2 ≤ a ∧
    Tendsto (fun r => (width r (T r) : ℝ) / packedLength r) atTop (𝓝 (3 / (4 * (a - 1)))) ∧
    Tendsto (fun r => (extra r (T r) : ℝ) / packedLength r) atTop (𝓝 (3 / (4 * (a - 1)))) := by
  have hh : 2 ≤ a := le_of_tendsto_of_tendsto first_limit ha
    (ht.mono fun r hr => div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
  have hs := ha.mul rank_small
  rw [mul_zero] at hs
  have ht' := productive_limit ht ha
  obtain ⟨hw, hg⟩ := effective_curve ht (hs.congr' (by
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp))
  have h (f : ℕ → ℕ → ℕ) (hf : Tendsto (fun r => (productive r (T r) : ℝ) * f r (T r) /
      ((r : ℝ) * packedLength r)) atTop (𝓝 (3 / 4))) :
      Tendsto (fun r => (f r (T r) : ℝ) / packedLength r) atTop (𝓝 (3 / (4 * (a - 1)))) := by
    have hu := hf.div ht' (by linarith)
    rw [div_div] at hu
    refine hu.congr' ?_
    filter_upwards [ht, eventually_ge_atTop 8] with r ht' hr
    have := (productive_ge hr ht').1
    have := degree_bounds r
    have hr' : 0 < r := by omega
    have he : 0 < productive r (T r) := by omega
    rw [Pi.div_apply]
    field_simp
  exact ⟨hh, h width hw, h extra hg⟩

theorem fastest_curve :
    Tendsto (fun r => (width r (firstClock r) : ℝ) / packedLength r) atTop (𝓝 (3 / 4)) ∧
    Tendsto (fun r => (extra r (firstClock r) : ℝ) / packedLength r) atTop (𝓝 (3 / 4)) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using
    (curve (T := firstClock) (Eventually.of_forall fun _ => le_rfl) first_limit).2

end PauliReadout.Saturated
