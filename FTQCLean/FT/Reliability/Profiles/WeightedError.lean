/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Profiles.WeightedDeficit

/-!
# The excess from a pair of different weights

In the block entropy estimate the error at the interpolation point `s`
is the positive part of `log (shape r x s)`. We compare this to differences
with `x = 0` and locate the part of the interval on which it is nonzero.
-/

open Real Set

namespace Reliability.Weighted

noncomputable section

/-- Linear interpolation between the two square roots of the weights. -/
def linear (r s : ℝ) : ℝ := 1 - s + s * r

/-- The factor left after dividing by the diagonal interpolation. -/
def shape (r x s : ℝ) : ℝ :=
  ((linear r s ^ 2 + s * x) * (linear r (1 - s) ^ 2 + s * x)) /
    (r ^ 2 * (1 + s * x) ^ 2)

/-- The positive contribution, before multiplication by the Taylor weight. -/
def excess (r x s : ℝ) : ℝ := max (log (shape r x s)) 0

/-- Difference of the comparison terms at the two square roots of odds. -/
def change (b a s : ℝ) : ℝ := log (shape b 0 s) - log (shape a 0 s)

theorem reflect_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

theorem linear_pos {r s : ℝ} (hr : 1 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < linear r s := by
  unfold linear
  nlinarith [hs.1]

theorem shape_pos {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < shape r x s := by
  have hp := linear_pos hr hs
  have hq := linear_pos hr (reflect_mem hs)
  have ht : 0 < r := by linarith
  have hu := hs.1
  unfold shape
  positivity

private theorem shape_le {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : s * (1 - s) * (r - 1) ^ 2 * (2 * r + s * (1 - s) * (r - 1) ^ 2) ≤
      (r ^ 2 - 1) * (s * x) * (1 + s * x)) : shape r x s ≤ 1 := by
  have hp : 0 < r := by linarith
  have hq := hs.1
  have hv := sub_nonneg.mpr hs.2
  unfold shape linear
  apply (div_le_one (by positivity)).mpr
  linarith [show 0 ≤ s * (1 - s) * (r - 1) ^ 2 * (s * x) by positivity]

private theorem vanish_of_le {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x)
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : shape r x s ≤ 1) : excess r x s = 0 := by
  exact max_eq_right (Real.log_nonpos (shape_pos hr hx hs).le hu)

theorem cutoff_vanish {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : cutoff r ≤ x) : excess r x s = 0 := by
  have ht : 0 < r + 1 := by linarith
  have hp : 0 < r := by linarith
  have hq := hs.1
  have hv := sub_nonneg.mpr hs.2
  have hh := sub_nonneg.mpr hr
  have h₀ := (div_le_iff₀ ht).mp hu
  have h₁ : 2 * r * (r - 1) ^ 2 ≤ (r ^ 2 - 1) * x := by
    linarith [mul_le_mul_of_nonneg_right h₀ hh]
  have h₂ : (r - 1) ^ 2 ≤ 2 * r * x := by nlinarith
  have h₃ : s * (1 - s) * (r - 1) ^ 2 ≤ s * (r - 1) ^ 2 := by
    gcongr
    nlinarith
  have h₄ : 2 * r + s * (1 - s) * (r - 1) ^ 2 ≤ 2 * r * (1 + s * x) := by
    linarith [mul_le_mul_of_nonneg_left h₂ hq]
  refine vanish_of_le hr hx hs (shape_le hr hx hs ?_)
  calc
    _ ≤ s * (r - 1) ^ 2 * (2 * r * (1 + s * x)) := by gcongr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ s * (1 + s * x) by positivity)]

theorem half_vanish {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : r - 1 ≤ x) (hs' : 1 / 2 ≤ s) : excess r x s = 0 := by
  have hp : 0 < r := by linarith
  have hq := hs.1
  have hv := sub_nonneg.mpr hs.2
  have hh := sub_nonneg.mpr hr
  have h₂ : (r - 1) ^ 2 ≤ (r + 1) * x := by nlinarith
  have h₃ : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have h₄ : (1 - s) * (2 * r + s * (1 - s) * (r - 1) ^ 2) ≤ (r + 1) * (1 + s * x) := by
    nlinarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ s * (r - 1) ^ 2 by positivity),
      mul_le_mul_of_nonneg_left h₂ hq]
  refine vanish_of_le hr hx hs (shape_le hr hx hs ?_)
  calc
    _ ≤ s * (r - 1) ^ 2 * ((r + 1) * (1 + s * x)) := by
      linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ s * (r - 1) ^ 2 by positivity)]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right hu
        (show 0 ≤ s * (r - 1) * (r + 1) * (1 + s * x) by positivity)]

private def spanFactor (r : ℝ) : ℝ := (r - 1) ^ 2 / r

private theorem span_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    spanFactor a ≤ spanFactor b := by
  have hp : 0 < a := by linarith
  have hq := hp.trans_le hab
  unfold spanFactor
  apply (div_le_div_iff₀ hp hq).mpr
  linarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a * b - 1 by nlinarith)]

private theorem shape_base {r : ℝ} (hr : 1 ≤ r) (s : ℝ) :
    shape r 0 s = (1 + s * (1 - s) * spanFactor r) ^ 2 := by
  have hp : 0 < r := by linarith
  unfold shape linear spanFactor
  field_simp
  ring

theorem shape_reflect {r : ℝ} (hr : 1 ≤ r) (s : ℝ) : shape r 0 (1 - s) = shape r 0 s := by
  rw [shape_base hr, shape_base hr]
  ring

theorem change_nonneg {a b s : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ change b a s := by
  have hp : 0 < a := by linarith
  have hv := hs.1
  have ht := sub_nonneg.mpr hs.2
  have hh : 0 ≤ spanFactor a := by unfold spanFactor; positivity
  apply sub_nonneg.mpr
  apply Real.log_le_log (shape_pos ha le_rfl hs)
  rw [shape_base ha, shape_base (ha.trans hab)]
  have he := span_le ha hab
  gcongr

theorem change_mono {a b s t : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) : change b a s ≤ change b a t := by
  have hv : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have hu : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, by linarith⟩
  have hb := ha.trans hab
  have h₁ := shape_pos ha le_rfl hv
  have h₂ := shape_pos ha le_rfl hu
  have h₃ := shape_pos hb le_rfl hv
  have h₄ := shape_pos hb le_rfl hu
  unfold change
  rw [← log_div h₃.ne' h₁.ne', ← log_div h₄.ne' h₂.ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ h₁ h₂).mpr
  have hspan := span_le ha hab
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hsa : 0 ≤ spanFactor a := by unfold spanFactor; positivity
  have hsb := hsa.trans hspan
  have hm : s * (1 - s) ≤ t * (1 - t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 1 - s - t by linarith)]
  have hp := sub_nonneg.mpr hv.2
  have hq := sub_nonneg.mpr hu.2
  have hq' := hu.1
  rw [shape_base hb, shape_base ha, shape_base hb, shape_base ha, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  linarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hspan)]

private theorem linear_mono {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    linear a s ≤ linear b s := by
  unfold linear
  linarith [mul_le_mul_of_nonneg_left hab hs.1]

private theorem ratio_shape {r x s : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hs : s ∈ Icc (0 : ℝ) 1) :
    shape r x s / shape r 0 s =
      (1 + s * x / linear r s ^ 2) * (1 + s * x / linear r (1 - s) ^ 2) /
        (1 + s * x) ^ 2 := by
  have hp : 0 < r := by linarith
  have hq := linear_pos hr hs
  have ht := linear_pos hr (reflect_mem hs)
  have hu := hs.1
  unfold shape
  field_simp
  ring

theorem excess_le {a b x s : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x)
    (hs : s ∈ Icc (0 : ℝ) 1) : excess b x s ≤ excess a x s + change b a s := by
  have hb := ha.trans hab
  have h₁ := shape_pos ha le_rfl hs
  have h₂ := shape_pos hb le_rfl hs
  have h₃ := shape_pos ha hx hs
  have h₄ := shape_pos hb hx hs
  have h : shape b x s / shape b 0 s ≤ shape a x s / shape a 0 s := by
    have hu := hs.1
    have hr := linear_pos ha hs
    have ht := linear_pos ha (reflect_mem hs)
    have hl := linear_mono hab hs
    have hk := linear_mono hab (reflect_mem hs)
    rw [ratio_shape hb hx hs, ratio_shape ha hx hs]
    gcongr
  have hh := Real.log_le_log (div_pos h₄ h₂) h
  rw [log_div h₄.ne' h₂.ne', log_div h₃.ne' h₁.ne'] at hh
  have hm := change_nonneg ha hab hs
  unfold excess
  refine max_le ?_ (add_nonneg (le_max_right _ _) hm)
  unfold change
  linarith [le_max_left (log (shape a x s)) 0]

/-- Pair the Taylor integrands at `s` and `1 - s`. -/
def folded (b x s : ℝ) : ℝ := (1 - s) * excess b x s + s * excess b x (1 - s)

theorem weighted_change {a b s : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (ht : s ≤ 1 / 2) :
    (1 - s) * change b a s ≤
      3 / 4 * change b a s + (1 / 4 - s) * change b a (1 / 4) := by
  rcases le_total s (1 / 4) with h|h
  · have hm := change_mono ha hab hs h (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h)]
  have hm := change_mono ha hab (by norm_num) h ht
  linarith [mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr h)]

/-- On the part up to `u` only the first half of the interval contributes. -/
theorem folded_le {a b u x s : ℝ} (ha : 1 ≤ a) (hau : a ≤ u) (hub : u ≤ b)
    (hx : 0 ≤ x) (hxa : cutoff a ≤ x) (hxu : u - 1 ≤ x)
    (hs : 0 ≤ s) (ht : s ≤ 1 / 2) :
    folded b x s ≤ change b u s + 3 / 4 * change u a s +
      (1 / 4 - s) * change u a (1 / 4) := by
  have hh : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have hu := ha.trans hau
  have h₁ := excess_le hu hub hx hh
  have h₂ := excess_le hu hub hx (reflect_mem hh)
  have h₃ := excess_le ha hau hx hh
  rw [cutoff_vanish ha hx hh hxa] at h₃
  have hm : change b u (1 - s) = change b u s := by
    unfold change
    rw [shape_reflect (hu.trans hub), shape_reflect hu]
  rw [half_vanish hu hx (reflect_mem hh) hxu (by linarith), hm] at h₂
  unfold folded
  have hn := sub_nonneg.mpr hh.2
  linarith [weighted_change ha hau hs ht, mul_le_mul_of_nonneg_left h₁ hn,
    mul_le_mul_of_nonneg_left h₂ hs, mul_le_mul_of_nonneg_left h₃ hn]

end

end Reliability.Weighted
