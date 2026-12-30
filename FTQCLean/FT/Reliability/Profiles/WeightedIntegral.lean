/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Profiles.WeightedError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar remainder at arbitrary temperature

We compare the integral of a positive remainder with the entropy deficit
of a two-point law. The integral is an ordinary interval integral. All bounds hold
for real parameters and include the endpoints of the allowed range of odds.
-/

open Real Set MeasureTheory

namespace Reliability.Weighted

noncomputable section

/-- Integrated extra cost of a block joining two different eigenspaces. -/
def correction (b x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (1 - s) * excess b x s

private theorem shape_log_cont {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    ContinuousOn (fun s ↦ log (shape r x s)) (Icc (0 : ℝ) 1) := by
  have hn : Continuous (fun s : ℝ ↦ (linear r s ^ 2 + s * x) *
      (linear r (1 - s) ^ 2 + s * x)) := by
    unfold linear
    fun_prop
  have hd : Continuous (fun s : ℝ ↦ r ^ 2 * (1 + s * x) ^ 2) := by fun_prop
  have hf : ContinuousOn (shape r x) (Icc (0 : ℝ) 1) := by
    refine hn.continuousOn.div hd.continuousOn ?_
    intro s hs
    have hp : 0 < r := by linarith
    have hq := hs.1
    positivity
  exact hf.log (fun _ hs ↦ (shape_pos hr hx hs).ne')

private theorem integrable_half {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntervalIntegrable f volume 0 (1 / 2) :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    (hf.mono (Icc_subset_Icc le_rfl (by norm_num)))

private theorem integrable_change {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (change b a) volume 0 (1 / 2) :=
  integrable_half ((shape_log_cont (ha.trans hab) le_rfl).sub (shape_log_cont ha le_rfl))

private theorem excess_cont {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    ContinuousOn (excess r x) (Icc (0 : ℝ) 1) :=
  (shape_log_cont hr hx).sup continuousOn_const

private theorem folded_cont {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    ContinuousOn (folded r x) (Icc (0 : ℝ) 1) := by
  have hc := excess_cont hr hx
  have he : ContinuousOn (fun s ↦ excess r x (1 - s)) (Icc (0 : ℝ) 1) :=
    hc.comp (f := fun s ↦ 1 - s) (by fun_prop) (fun _ hs ↦ reflect_mem hs)
  exact ((continuousOn_const.sub continuousOn_id).mul hc).add (continuousOn_id.mul he)

private theorem correction_eq {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    correction r x = ∫ s in (0 : ℝ)..1 / 2, folded r x s := by
  let f (s : ℝ) := (1 - s) * excess r x s
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (excess_cont hr hx)
  have he : ContinuousOn (fun s ↦ f (1 - s)) (Icc (0 : ℝ) 1) :=
    hc.comp (f := fun s ↦ 1 - s) (by fun_prop) (fun _ hs ↦ reflect_mem hs)
  have hg : IntervalIntegrable f volume (1 / 2) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (hc.mono (Icc_subset_Icc (by norm_num) le_rfl))
  have hs : folded r x = fun s ↦ f s + f (1 - s) := by
    funext s
    simp [folded, f]
  rw [hs, intervalIntegral.integral_add (integrable_half hc) (integrable_half he),
    intervalIntegral.integral_comp_sub_left f 1]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals (integrable_half hc) hg).symm

private def antideriv (r s : ℝ) : ℝ :=
  2 / (r - 1) * ((linear r s * log (linear r s) - linear r s) -
    (linear r (1 - s) * log (linear r (1 - s)) - linear r (1 - s))) - 2 * s * log r

private theorem xlog {f : ℝ → ℝ} {a s : ℝ} (hd : HasDerivAt f a s) (hp : 0 < f s) :
    HasDerivAt (fun t ↦ f t * log (f t) - f t) (a * log (f s)) s := by
  refine ((hd.mul (hd.log hp.ne')).sub hd).congr_deriv ?_
  field_simp
  ring

private theorem antideriv_deriv {r s : ℝ} (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (antideriv r) (log (shape r 0 s)) s := by
  have hp : 0 < r := by linarith
  have ht := sub_pos.mpr hr
  have h₁ := linear_pos hr.le hs
  have h₂ := linear_pos hr.le (reflect_mem hs)
  have hu : HasDerivAt (linear r) (r - 1) s := by
    refine (((hasDerivAt_id' s).const_sub 1).add
      ((hasDerivAt_id' s).mul_const r)).congr_deriv ?_
    ring
  have hv : HasDerivAt (fun z ↦ linear r (1 - z)) (1 - r) s := by
    have hh := (hasDerivAt_id' s).const_sub 1
    refine ((hh.const_sub 1).add (hh.mul_const r)).congr_deriv ?_
    ring
  have hd := (((xlog hu h₁).sub (xlog hv h₂)).const_mul (2 / (r - 1))).sub
    (((hasDerivAt_id' s).const_mul 2).mul_const (log r))
  refine hd.congr_deriv ?_
  simp only [shape, mul_zero, add_zero, one_pow, mul_one]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  push_cast
  field_simp
  ring

private theorem integral_base {r : ℝ} (hr : 1 < r) :
    (∫ s in (0 : ℝ)..1 / 2, log (shape r 0 s)) = potential r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := antideriv r)
    (fun s hs ↦ antideriv_deriv hr (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      exact ⟨hs.1, by linarith [hs.2]⟩))
    (integrable_half (shape_log_cont hr.le le_rfl))]
  unfold antideriv potential
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  simp only [sub_self, mul_zero, zero_sub, sub_zero]
  simp only [linear, sub_zero, zero_mul, add_zero, log_one, mul_zero, sub_self, one_mul, zero_add]
  have hp := sub_pos.mpr hr
  field_simp
  ring

private theorem integral_change {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ s in (0 : ℝ)..1 / 2, change b a s) = potential b - potential a := by
  have hb := ha.trans_le hab
  unfold change
  rw [intervalIntegral.integral_sub (integrable_half (shape_log_cont hb.le le_rfl))
    (integrable_half (shape_log_cont ha.le le_rfl)), integral_base hb, integral_base ha]

private theorem centered (c : ℝ) : (∫ s in (0 : ℝ)..1 / 2, (1 / 4 - s) * c) = 0 := by
  let f (s : ℝ) := (1 / 4 - s) * c
  have he : (fun s : ℝ ↦ f (1 / 2 - s)) = fun s ↦ -f s := by
    funext s
    unfold f
    ring
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) f (1 / 2)
  rw [he, intervalIntegral.integral_neg, sub_self, sub_zero] at hh
  change (∫ s in (0 : ℝ)..1 / 2, f s) = 0
  linarith

theorem correction_le {a b u x : ℝ} (ha : 1 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hx : 0 ≤ x) (hxa : cutoff a ≤ x) (hxu : u - 1 ≤ x) :
    correction b x ≤ potential b - potential u + 3 / 4 * (potential u - potential a) := by
  have hu := ha.trans_le hau
  have hb := hu.trans_le hub
  have h₁ := integrable_change hu.le hub
  have h₂ := (integrable_change ha.le hau).const_mul (3 / 4)
  have h₃ : IntervalIntegrable (fun s ↦ (1 / 4 - s) * change u a (1 / 4)) volume 0 (1 / 2) :=
    (show Continuous (fun s ↦ (1 / 4 - s) * change u a (1 / 4)) by fun_prop).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (integrable_half (folded_cont hb.le hx)) ((h₁.add h₂).add h₃)
    (fun s hs ↦ folded_le ha.le hau hub hx hxa hxu hs.1 hs.2)
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    integral_change hu hub, integral_change ha hau, centered, add_zero] at hh
  rw [correction_eq hb.le hx]
  exact hh

private theorem correction_zero {b x : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x)
    (hxb : cutoff b ≤ x) : correction b x = 0 := by
  have he : EqOn (fun s ↦ (1 - s) * excess b x s) (fun _ ↦ 0) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [cutoff_vanish hb hx hs hxb, mul_zero]
  unfold correction
  rw [intervalIntegral.integral_congr he]
  simp

private theorem exists_cutoff {b x : ℝ} (hb : 1 ≤ b) (hx : 0 < x)
    (hxb : x < cutoff b) : ∃ a : ℝ, 1 < a ∧ a ≤ b ∧ cutoff a = x := by
  have hc : ContinuousOn cutoff (Icc 1 b) := by
    have hn : Continuous (fun t : ℝ ↦ 2 * t * (t - 1)) := by fun_prop
    have hd : Continuous (fun t : ℝ ↦ t + 1) := by fun_prop
    refine hn.continuousOn.div hd.continuousOn ?_
    intro t ht
    linarith [ht.1]
  have hc₁ : cutoff 1 = 0 := by norm_num [cutoff]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb hc
    (show x ∈ Icc (cutoff 1) (cutoff b) from ⟨by linarith, hxb.le⟩)
  have ht : 1 < a := ha.1.lt_of_ne (by rintro rfl; linarith)
  exact ⟨a, ht, ha.2, he⟩

/-- For odds `r ^ 2`, the correction charged to
any block with weight ratio `b ∈ [1,r]` is at most the two-point deficit.
The positive increment `x` is unrestricted. -/
theorem scalar {r b x : ℝ} (hb : 1 ≤ b) (hbr : b ≤ r) (hx : 0 < x) :
    cost r x + correction b x ≤ bound r := by
  rcases le_or_gt (cutoff b) x with h|h
  · rw [correction_zero hb hx.le h, add_zero]
    exact cost_le_bound (hb.trans hbr) hx
  obtain ⟨a, ha, hab, he⟩ := exists_cutoff hb hx h
  let u := min b (x + 1)
  have hau : a ≤ u := le_min hab (by linarith [(cutoff_bounds ha).1])
  have hub : u ≤ b := min_le_left _ _
  have hxu : u - 1 ≤ x := by linarith [show u ≤ x + 1 from min_le_right _ _]
  have hu := ha.trans_le hau
  have hc := correction_le ha hau hub hx.le he.le hxu
  have hs := potential_difference_second ha hau hx he.ge
  have ht : potential b - potential u ≤ deficit b x - deficit u x := by
    rcases le_total b (x + 1) with hm|hm
    · simp [u, min_eq_left hm]
    apply potential_difference_first hu hub hx
    simp [u, min_eq_right hm]
  have hp := deficit_nonneg ha hx
  have hd := deficit_mono (ha.trans_le hab) hbr hx (h.le.trans
    (cutoff_bounds (ha.trans_le hab)).2)
  have hr := (ha.trans_le hab).trans_le hbr
  rw [bound, ite_eq_right hr.ne']
  have hh : correction b x ≤ deficit r x := by linarith
  unfold deficit at hh
  linarith

end

end Reliability.Weighted
