/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Rows

/-!
# Check-weight tails near the leading packing rate

The relative excess `g` above the leading packing cost approaches
zero from above. For any fixed `c < 3/8`, every generating list has
at least `(1-o(1)) r` checks of weight at least `c log(1/g)/p`.
In particular a code with a rate-optimal number of checks cannot
have bounded check weights, or even weights bounded by `O(1/p)`.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory

/-- Excess over the leading cost per logical site. -/
def gap (k r : ℕ) (p : ℝ) := r * log 2 / (k * p * log p⁻¹) - 1

/-- The multiplier required over the inverse-noise weight scale. -/
def stretch (k r : ℕ) (p : ℝ) := log (gap k r p)⁻¹

namespace Efficient

variable {α : Type*} {l : Filter α} {K R : α → ℕ} {P : α → ℝ} {H : α → ℝ → ℕ}
  {a c δ : ℝ}

theorem gap_zero (h : Efficient l K R P) : Tendsto (fun i => gap (K i) (R i) (P i)) l (𝓝 0) := by
  simpa only [gap, sub_self] using h.rate.sub_const 1

/-- In this regime the gap is eventually positive, with a
lower bound on the scale `1/log(1/p)`. -/
theorem gap_bounds (h : Efficient l K R P) :
    ∀ᶠ i in l, 1 / log (P i)⁻¹ ≤ gap (K i) (R i) (P i) ∧
      gap (K i) (R i) (P i) ≤ 1 := by
  have h₁ : 1 < 1 + log 3 := by linarith [log_pos (by norm_num : (1 : ℝ) < 3)]
  filter_upwards [h.additive h₁, h.test, h.log_growth.eventually (eventually_gt_atTop 0),
    h.gap_zero.eventually_lt_const zero_lt_one] with i hi ht hl hg
  have := ht.positive
  have := ht.payload
  refine ⟨?_, hg.le⟩
  rw [gap, le_sub_iff_add_le, le_div_iff₀ (by positivity), add_mul,
    mul_left_comm, div_mul_cancel₀ _ hl.ne']
  linarith only [hi]

theorem gap_pos (h : Efficient l K R P) : ∀ᶠ i in l, 0 < gap (K i) (R i) (P i) := by
  filter_upwards [h.gap_bounds, h.log_growth.eventually (eventually_gt_atTop 0)] with i hi hl
  exact lt_of_lt_of_le (by positivity) hi.1

theorem stretch_growth (h : Efficient l K R P) :
    Tendsto (fun i => stretch (K i) (R i) (P i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.gap_zero, h.gap_pos⟩))

theorem short_stretch (h : Efficient l K R P) :
    Tendsto (fun i => stretch (K i) (R i) (P i) / (K i * P i)) l (𝓝 0) := by
  have hh := h.many.inv_tendsto_atTop
  change Tendsto (fun i => (K i * P i / log (P i)⁻¹)⁻¹) l (𝓝 0) at hh
  simp only [inv_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [h.test, h.stretch_growth.eventually (eventually_gt_atTop 0)] with i hi hs
    exact div_nonneg hs.le (mul_nonneg (Nat.cast_nonneg _) hi.positive.le)
  filter_upwards [h.test, h.log_growth.eventually (eventually_gt_atTop 0), h.gap_bounds,
    h.gap_pos] with i hi hl hg hG
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hi.positive.le)
  have h₁ := one_div_le_one_div_of_le (by positivity) hg.1
  rw [one_div, one_div, one_div, inv_inv] at h₁
  unfold stretch
  linarith only [h₁, log_le_sub_one_of_pos (inv_pos.mpr hG)]

/-- The fraction of the rank that can be lost in the tail count
when the exponential parameter is `a log(1/g)`. -/
theorem few_short (h : Efficient l K R P) (ha : a < 1 / 2) :
    Tendsto (fun i => 4 * √(gap (K i) (R i) (P i)) *
      exp (a * stretch (K i) (R i) (P i))) l (𝓝 0) := by
  have hg := h.stretch_growth.const_mul_atTop (sub_pos.mpr ha)
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul 4
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.gap_pos] with i hi
  simp only [Function.comp_apply, stretch, log_inv]
  rw [mul_assoc, ← exp_log (sqrt_pos.mpr hi), log_sqrt hi.le, ← exp_add]
  congr 2
  ring

/-- **At least `(1−o(1))r` long checks.** The number on the right
includes all measured rows. No basis assumption is required. -/
theorem heavy (h : Efficient l K R P)
    (ht : ∀ᶠ i in l, RowTest (K i) (R i) (P i) (H i))
    (hc : 0 ≤ c) (hc' : c < 3 / 8) (hδ : δ < 1) :
    ∀ᶠ i in l, R i * δ ≤ H i (c * stretch (K i) (R i) (P i) / P i) := by
  obtain ⟨a, ha, ha'⟩ := exists_between (by linarith : 4 * c / 3 < 1 / 2)
  have ha₀ : 0 < a := by linarith
  have hu := ((h.short_stretch.const_mul a).const_add 1).const_mul (4 * c)
  have hv := ((h.noise.const_mul 5).const_sub 3).mul_const a
  simp only [mul_zero, add_zero, sub_zero, mul_one] at hu hv
  filter_upwards [ht, h.gap_bounds, h.noise.eventually_lt_const (by norm_num :
    (0 : ℝ) < 1 / 2), h.log_growth.eventually (eventually_ge_atTop 1),
    h.many.eventually (eventually_ge_atTop 1), h.stretch_growth.eventually
    (eventually_gt_atTop 0), hu.eventually_lt hv (by linarith),
    (h.few_short ha').eventually_lt_const (sub_pos.mpr hδ)]
    with i hi hg hp hL hx hs hq hb
  have hp₀ := hi.positive
  have hk := hi.payload
  have hl := zero_lt_one.trans_le hL
  have hG : R i * log 2 ≤ (1 + gap (K i) (R i) (P i)) * (K i * P i) * log (P i)⁻¹ := by
    rw [gap, add_sub_cancel, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (show δ ≤ 1 - 4 * √(gap (K i) (R i) (P i)) *
    exp (a * stretch (K i) (R i) (P i)) by linarith only [hb]) (Nat.cast_nonneg _))
    (hi.quantile hp.le hL ((one_le_div hl).mp hx) hg.1 hg.2 hG
      (by positivity) (by positivity) ?_)
  rw [mul_div_cancel₀ _ hp₀.ne', mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hq.le hs.le]

/-- Under a fixed additive allowance the logarithm of the inverse
relative gap is at least `log log(1/p)` up to a constant. -/
theorem additive_stretch (h : Efficient l K R P)
    (hr : ∀ᶠ i in l, R i * log 2 ≤ (K i + (R i : ℝ)) * P i * (log (P i)⁻¹ + a)) :
    ∀ᶠ i in l, log (log (P i)⁻¹) - log (|a| + 1) ≤ stretch (K i) (R i) (P i) := by
  filter_upwards [hr, h.test, h.gap_pos, h.log_growth.eventually (eventually_gt_atTop 0),
    (h.rank_over_payload_log a).eventually_lt_const zero_lt_one] with i hi ht hg hl hx
  have hk := ht.payload
  have hp := ht.positive
  rw [div_lt_iff₀ (by positivity), one_mul] at hx
  have hu : gap (K i) (R i) (P i) ≤ (|a| + 1) / log (P i)⁻¹ := by
    rw [gap, sub_le_iff_le_add, div_le_iff₀ (by positivity), add_mul,
      mul_left_comm, div_mul_cancel₀ _ hl.ne']
    linarith only [hi, mul_lt_mul_of_pos_right hx hp,
      mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity : 0 ≤ K i * P i)]
  have hh := log_le_log hg hu
  rw [log_div (by positivity) hl.ne'] at hh
  rw [stretch, log_inv (gap _ _ _)]
  linarith only [hh]

/-- **Universal log-log penalty.** With `r log 2 ≤ np(log(1/p)+a)`
for any constant `a`, at least `(1-o(1))r` rows have weight at
least `c log log(1/p)/p` for every `c<3/8`. -/
theorem additive_heavy (h : Efficient l K R P)
    (ht : ∀ᶠ i in l, RowTest (K i) (R i) (P i) (H i))
    (hH : ∀ᶠ i in l, Antitone (H i))
    (hr : ∀ᶠ i in l, R i * log 2 ≤ (K i + (R i : ℝ)) * P i * (log (P i)⁻¹ + a))
    (hc : 0 ≤ c) (hc' : c < 3 / 8) (hδ : δ < 1) :
    ∀ᶠ i in l, R i * δ ≤ H i (c * log (log (P i)⁻¹) / P i) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hc'
  have hb₀ := hc.trans hb.le
  have hs := (tendsto_log_atTop.comp h.log_growth).eventually
    (eventually_ge_atTop (b * log (|a| + 1) / (b - c)))
  filter_upwards [h.heavy ht hb₀ hb' hδ, h.additive_stretch hr, hs, hH, h.test]
    with i hi hu hv ha hj
  rw [div_le_iff₀ (sub_pos.mpr hb)] at hv
  simp only [Function.comp_apply] at hv
  refine hi.trans (Nat.cast_le.mpr (ha (div_le_div_of_nonneg_right ?_ hj.positive.le)))
  linarith only [hv, mul_le_mul_of_nonneg_left hu hb₀]

end Efficient

end StabCode.Memory
