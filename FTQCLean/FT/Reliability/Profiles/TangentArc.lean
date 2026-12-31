/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tangent extension at the minimum of the slope

Suppose that the second derivative of a function is nonpositive
on an interval. Cut off the graph on the left at the point where its
slope is least. The extension by the tangent is nonnegative. It lies
below the original graph after a rescaling determined at zero.
-/

open Set Real

namespace Reliability.Potts

noncomputable section

/-- A function and its first two derivatives on the half-open unit interval. -/
structure Arc where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  curv : ℝ → ℝ
  hasSlope : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt val (slope x) x
  hasCurv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt slope (curv x) x
  cont : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousAt curv x
  edge : ContinuousAt val 1

namespace Arc

/-- Subtract a multiple of an arc, including its derivatives. -/
def shift (f : Arc) (c : ℝ) (g : Arc) : Arc where
  val x := f.val x - c * g.val x
  slope x := f.slope x - c * g.slope x
  curv x := f.curv x - c * g.curv x
  hasSlope x hx := (f.hasSlope x hx).fun_sub ((g.hasSlope x hx).const_mul c)
  hasCurv x hx := (f.hasCurv x hx).fun_sub ((g.hasCurv x hx).const_mul c)
  cont x hx := (f.cont x hx).sub (continuousAt_const.mul (g.cont x hx))
  edge := f.edge.sub (continuousAt_const.mul g.edge)

theorem slope_zero {f : Arc} {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x ∈ Ico (0 : ℝ) 1, f.val z ≤ f.val x) :
    f.slope z = 0 := by
  have hm : IsMinOn f.val (Ico 0 1) z := fun x hx ↦ h x hx
  exact (hm.isLocalMin (Ico_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero
    (f.hasSlope z ⟨hz.1.le, hz.2⟩)

/-- The hypotheses on the graph of the difference needed for the tangent argument. -/
structure Valley (f : Arc) : Prop where
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f.val x
  start : 0 < f.val 0
  flat : f.slope 0 = 0
  touch : ∃ z ∈ Ioo (0 : ℝ) 1, f.val z = 0
  between : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → y ≤ z → z < 1 →
    f.curv x ≤ 0 → f.curv z ≤ 0 → f.curv y ≤ 0

/-- A cut before a minimum of the graph. -/
structure Cut (f : Arc) (s : ℝ) : Prop where
  inside : s ∈ Ioo (0 : ℝ) 1
  horizontal : f.curv s = 0
  negative : f.slope s < 0
  least : ∀ x ∈ Icc (0 : ℝ) s, f.slope s ≤ f.slope x

theorem Valley.exists_cut {f : Arc} (hf : f.Valley) : ∃ s, f.Cut s := by
  obtain ⟨z, hz, hzero⟩ := hf.touch
  have hz' : f.slope z = 0 := slope_zero hz fun x hx ↦ hzero ▸ hf.nonneg x (Ico_subset_Icc_self hx)
  have hs : ∀ x ∈ Icc (0 : ℝ) z, x ∈ Ico (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hz.2⟩
  have hfc : ContinuousOn f.val (Icc 0 z) :=
    fun x hx ↦ (f.hasSlope x (hs x hx)).continuousAt.continuousWithinAt
  have hfd : ContinuousOn f.slope (Icc 0 z) :=
    fun x hx ↦ (f.hasCurv x (hs x hx)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f.val f.slope hz.1 hfc
    (fun x hx ↦ f.hasSlope x (hs x (Ioo_subset_Icc_self hx)))
  have hu' : f.slope u < 0 := by
    rw [he, hzero, zero_sub, sub_zero]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hf.start) hz.1
  obtain ⟨s, hs', hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hz.1.le) hfd
  have hn := lt_of_le_of_lt (hmin (Ioo_subset_Icc_self hu)) hu'
  have h0 : 0 < s := hs'.1.lt_of_ne (by
    rintro rfl
    exact hn.ne hf.flat)
  have h1 : s < z := hs'.2.lt_of_ne (by
    rintro rfl
    exact hn.ne hz')
  refine ⟨s, ⟨h0, h1.trans hz.2⟩, ?_, hn, fun x hx ↦ hmin ⟨hx.1, hx.2.trans h1.le⟩⟩
  exact (hmin.isLocalMin (Icc_mem_nhds h0 h1)).hasDerivAt_eq_zero
    (f.hasCurv s (hs s hs'))


private def join (s : ℝ) (g f : ℝ → ℝ) (x : ℝ) := if x < s then g x else f x

private theorem join_left {s : ℝ} {g f : ℝ → ℝ} (hm : g s = f s) :
    ∀ x ∈ Iic s, join s g f x = g x := by
  intro x hx
  rcases (show x ≤ s from hx).eq_or_lt with rfl | h
  · simp [join, hm]
  exact ite_eq_left h

private theorem join_right (s : ℝ) (g f : ℝ → ℝ) :
    ∀ x ∈ Ici s, join s g f x = f x :=
  fun _ hx ↦ ite_eq_right (not_lt.mpr hx)

private theorem deriv_join {s x : ℝ} {g f g' f' : ℝ → ℝ}
    (hm : g s = f s) (hm' : g' s = f' s)
    (hg : HasDerivAt g (g' x) x) (hf : HasDerivAt f (f' x) x) :
    HasDerivAt (join s g f) (join s g' f' x) x := by
  rcases lt_trichotomy x s with h | rfl | h
  · rw [join_left hm' x h.le]
    exact hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Iic_mem_nhds h) (join_left hm))
  · rw [join_right _ _ _ x (le_refl x)]
    rw [hm'] at hg
    have hu := (hg.hasDerivWithinAt.congr (join_left hm) (join_left hm x (le_refl x))).union
      (hf.hasDerivWithinAt.congr (join_right _ _ _) (join_right _ _ _ x (le_refl x)))
    exact hu.hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  rw [join_right _ _ _ x h.le]
  exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (Ici_mem_nhds h) (join_right _ _ _))

private theorem cont_join {s x : ℝ} {g f : ℝ → ℝ}
    (hm : g s = f s) (hg : ContinuousAt g x) (hf : ContinuousAt f x) :
    ContinuousAt (join s g f) x := by
  rcases lt_trichotomy x s with h | rfl | h
  · exact hg.congr (Filter.eventually_of_mem (Iic_mem_nhds h)
      fun y hy ↦ (join_left hm y hy).symm)
  · have hu := (hg.continuousWithinAt.congr (join_left hm) (join_left hm x (le_refl x))).union
      (hf.continuousWithinAt.congr (join_right _ _ _) (join_right _ _ _ x (le_refl x)))
    exact hu.continuousAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  exact hf.congr (Filter.eventually_of_mem (Ici_mem_nhds h)
    fun y hy ↦ (join_right s g f y hy).symm)

/-- Extend the right side of the graph by the tangent at the cut. -/
def extend (f : Arc) (s : ℝ) (hs : f.Cut s) : Arc where
  val := join s (fun x ↦ f.val s + (x - s) * f.slope s) f.val
  slope := join s (fun _ ↦ f.slope s) f.slope
  curv := join s (fun _ ↦ 0) f.curv
  hasSlope x hx := by
    refine deriv_join (by simp) rfl ?_ (f.hasSlope x hx)
    simpa using (((hasDerivAt_id' x).sub_const s).mul_const (f.slope s)).const_add (f.val s)
  hasCurv x hx := deriv_join rfl hs.horizontal.symm (hasDerivAt_const _ _) (f.hasCurv x hx)
  cont x hx := cont_join hs.horizontal.symm continuousAt_const (f.cont x hx)
  edge := cont_join (by simp) (by fun_prop) f.edge

theorem extend_left {f : Arc} {s x : ℝ} (hs : f.Cut s) (hx : x ≤ s) :
    (f.extend s hs).val x = f.val s + (x - s) * f.slope s :=
  join_left (g := fun y ↦ f.val s + (y - s) * f.slope s) (f := f.val) (by simp) x hx

theorem extend_right {f : Arc} {s x : ℝ} (hs : f.Cut s) (hx : s ≤ x) :
    (f.extend s hs).val x = f.val x :=
  join_right s (fun y ↦ f.val s + (y - s) * f.slope s) f.val x hx



private theorem mean {g h : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hab : a ≤ b) (hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (h x) x) :
    ∃ t ∈ Icc a b, g b - g a = (b - a) * h t := by
  rcases hab.eq_or_lt with rfl | hh
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hm : ∀ x ∈ Icc a b, HasDerivAt g (h x) x :=
    fun x hx ↦ hd x ⟨ha.trans hx.1, hx.2.trans_lt hb⟩
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g h hh
    (fun x hx ↦ (hm x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hm x (Ioo_subset_Icc_self hx))
  exact ⟨x, Ioo_subset_Icc_self hx, by rw [he, mul_div_cancel₀ _ (sub_pos.mpr hh).ne']⟩

theorem Cut.start {f : Arc} {s : ℝ} (hs : f.Cut s) :
    f.val 0 ≤ (f.extend s hs).val 0 := by
  rw [extend_left hs hs.inside.1.le]
  obtain ⟨x, hx, he⟩ := mean le_rfl hs.inside.2 hs.inside.1.le f.hasSlope
  linarith [mul_le_mul_of_nonneg_left (hs.least x hx) hs.inside.1.le]

theorem Cut.nonneg {f : Arc} {s : ℝ} (hs : f.Cut s) (hf : f.Valley)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ (f.extend s hs).val x := by
  rcases le_total x s with h | h
  · rw [extend_left hs h]
    exact add_nonneg (hf.nonneg s (Ioo_subset_Icc_self hs.inside))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hs.negative.le)
  rw [extend_right hs h]
  exact hf.nonneg x hx



private theorem after_drop {f : Arc} {s t x : ℝ} (hs : f.Cut s) (hf : f.Valley)
    (ht : 0 ≤ t) (hx : t ≤ x) (hxs : x ≤ s) (hn : f.slope t < 0) :
    f.slope x ≤ f.slope t := by
  obtain ⟨d, hd, he⟩ := mean le_rfl ((hx.trans hxs).trans_lt hs.inside.2) ht f.hasCurv
  rw [hf.flat, sub_zero, sub_zero] at he
  have hn' : f.curv d ≤ 0 := by
    by_contra! h
    exact hn.not_ge (he.symm ▸ mul_nonneg ht h.le)
  obtain ⟨y, hy, he'⟩ := mean ht (hxs.trans_lt hs.inside.2) hx f.hasCurv
  apply sub_nonpos.mp
  rw [he']
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx)
    (hf.between hd.1 (hd.2.trans hy.1) (hy.2.trans hxs) hs.inside.2 hn' hs.horizontal.le)

/-- Inequality for a rescaled tangent extension in the interpolation lemma. -/
theorem Cut.scaled_le {f : Arc} {s c : ℝ} (hs : f.Cut s) (hf : f.Valley)
    (hc : 0 ≤ c) (hc' : c * (f.extend s hs).val 0 ≤ f.val 0)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    c * (f.extend s hs).val x ≤ f.val x := by
  have hm : 0 < (f.extend s hs).val 0 := hf.start.trans_le hs.start
  have hc1 : c ≤ 1 := (mul_le_mul_iff_left₀ hm).mp
    (by simpa using hc'.trans hs.start)
  rcases le_total s x with h | h
  · rw [extend_right hs h]
    exact mul_le_of_le_one_left (hf.nonneg x hx) hc1
  rw [extend_left hs h]
  rw [extend_left hs hs.inside.1.le] at hc'
  obtain ⟨t, ht, he⟩ := mean le_rfl (h.trans_lt hs.inside.2) hx.1 f.hasSlope
  by_cases hh : c * f.slope s ≤ f.slope t
  · linarith [mul_le_mul_of_nonneg_left hh hx.1]
  have hn := lt_of_not_ge hh
  have hn' := hn.trans_le (mul_nonpos_of_nonneg_of_nonpos hc hs.negative.le)
  obtain ⟨u, hu, he'⟩ := mean hx.1 hs.inside.2 h f.hasSlope
  have hdrop := after_drop hs hf ht.1 (ht.2.trans hu.1) hu.2 hn'
  have hu' := mul_le_mul_of_nonneg_left (hdrop.trans hn.le) (sub_nonneg.mpr h)
  have he'' := mul_le_of_le_one_left (hf.nonneg s (Ioo_subset_Icc_self hs.inside)) hc1
  linarith



/-- The order on weighted second derivatives used in the tail comparison. -/
def Rising (f : Arc) (s : ℝ) : Prop :=
  MonotoneOn (fun x ↦ x * f.curv x) (Ico s 1)

/-- The upper and lower bounds may have different curvature on the left. -/
structure Sandwich (u d j : Arc) : Prop where
  start : j.val 0 = 0
  lower : ∀ x ∈ Icc (0 : ℝ) 1, u.val x ≤ j.val x
  upper : ∀ x ∈ Icc (0 : ℝ) 1, j.val x ≤ d.val x
  rising : j.Rising 0

private theorem rising_glue {s c : ℝ} {j f g : Arc}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : f.Rising 0) (hg : g.Rising s)
    (hl : ∀ x ≤ s, j.curv x = f.curv x)
    (hr : ∀ x ≥ s, j.curv x = (1 - c) * f.curv x + c * g.curv x) :
    j.Rising 0 := by
  have left : MonotoneOn (fun x ↦ x * j.curv x) (Icc 0 s) := by
    intro x hx y hy hxy
    change x * j.curv x ≤ y * j.curv y
    rw [hl x hx.2, hl y hy.2]
    exact hf ⟨hx.1, hx.2.trans_lt hs.2⟩ ⟨hy.1, hy.2.trans_lt hs.2⟩ hxy
  have right : j.Rising s := by
    intro x hx y hy hxy
    change x * j.curv x ≤ y * j.curv y
    rw [hr x hx.1, hr y hy.1]
    have h₁ : x * f.curv x ≤ y * f.curv y :=
      hf ⟨hs.1.le.trans hx.1, hx.2⟩ ⟨hs.1.le.trans hy.1, hy.2⟩ hxy
    have h₂ : x * g.curv x ≤ y * g.curv y := hg hx hy hxy
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hc1), mul_le_mul_of_nonneg_left h₂ hc]
  intro x hx y hy hxy
  rcases le_total s x with hx' | hx'
  · exact right ⟨hx', hx.2⟩ ⟨hx'.trans hxy, hy.2⟩ hxy
  rcases le_total y s with hy' | hy'
  · exact left ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ hxy
  exact (left ⟨hx.1, hx'⟩ ⟨hs.1.le, le_rfl⟩ hx').trans
    (right ⟨le_rfl, hs.2⟩ ⟨hy', hy.2⟩ hy')

theorem extend_curv_left {f : Arc} {s x : ℝ} (hs : f.Cut s) (hx : x ≤ s) :
    (f.extend s hs).curv x = 0 :=
  join_left (g := fun _ ↦ 0) (f := f.curv) hs.horizontal.symm x hx

theorem extend_curv_right {f : Arc} {s x : ℝ} (hs : f.Cut s) (hx : s ≤ x) :
    (f.extend s hs).curv x = f.curv x :=
  join_right s (fun _ ↦ 0) f.curv x hx



/-- Tangent interpolation. Only one of the proposed bounds needs the required
curvature on the whole interval. The other needs it from the cut onwards. -/
theorem interpolate {d u : Arc} (hd : 0 ≤ d.val 0) (hu : u.val 0 ≤ 0)
    (hf : (d.shift 1 u).Valley)
    (hr : ∀ s ∈ Ioo (0 : ℝ) 1, d.curv s = u.curv s →
      (d.Rising 0 ∧ u.Rising s) ∨ (u.Rising 0 ∧ d.Rising s)) :
    ∃ j : Arc, Sandwich u d j := by
  obtain ⟨s, hs⟩ := hf.exists_cut
  let m := (d.shift 1 u).extend s hs
  have hm : 0 < m.val 0 := hf.start.trans_le hs.start
  have hb : d.val 0 - u.val 0 ≤ m.val 0 := by
    simpa [shift] using (show d.val 0 - 1 * u.val 0 ≤ m.val 0 from hs.start)
  have he : d.curv s = u.curv s := by
    simpa [shift, sub_eq_zero] using hs.horizontal
  have hl : ∀ x ≤ s, m.curv x = 0 := fun _ hx ↦ extend_curv_left hs hx
  have ht : ∀ x ≥ s, m.curv x = d.curv x - u.curv x := by
    intro x hx
    simpa [shift] using (show m.curv x = d.curv x - 1 * u.curv x from extend_curv_right hs hx)
  rcases hr s hs.inside he with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
  · let c := d.val 0 / m.val 0
    have hc : 0 ≤ c := div_nonneg hd hm.le
    have hc1 : c ≤ 1 := (div_le_one hm).mpr (by linarith)
    have hc0 : c * m.val 0 = d.val 0 := div_mul_cancel₀ _ hm.ne'
    refine ⟨d.shift c m, ?_, ?_, ?_, rising_glue hs.inside hc hc1 ha ha' ?_ ?_⟩
    · exact sub_eq_zero.mpr hc0.symm
    · intro x hx
      have h : c * m.val x ≤ d.val x - 1 * u.val x :=
        hs.scaled_le hf hc (by change c * m.val 0 ≤ d.val 0 - 1 * u.val 0; linarith) x hx
      change u.val x ≤ d.val x - c * m.val x
      linarith
    · intro x hx
      exact sub_le_self _ (mul_nonneg hc (hs.nonneg hf x hx))
    · intro x hx
      simp [shift, hl x hx]
    · intro x hx
      simp only [shift, ht x hx]
      ring
  let c := -u.val 0 / m.val 0
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hu) hm.le
  have hc1 : c ≤ 1 := (div_le_one hm).mpr (by linarith)
  have hc0 : c * m.val 0 = -u.val 0 := div_mul_cancel₀ _ hm.ne'
  refine ⟨u.shift (-c) m, ?_, ?_, ?_, rising_glue hs.inside hc hc1 ha ha' ?_ ?_⟩
  · change u.val 0 - -c * m.val 0 = 0
    linarith
  · intro x hx
    change u.val x ≤ u.val x - -c * m.val x
    have hb' : 0 ≤ c * m.val x := mul_nonneg hc (hs.nonneg hf x hx)
    linarith
  · intro x hx
    have h : c * m.val x ≤ d.val x - 1 * u.val x :=
      hs.scaled_le hf hc (by change c * m.val 0 ≤ d.val 0 - 1 * u.val 0; linarith) x hx
    change u.val x - -c * m.val x ≤ d.val x
    linarith
  · intro x hx
    simp [shift, hl x hx]
  · intro x hx
    simp only [shift, ht x hx]
    ring


end Arc

end

end Reliability.Potts
