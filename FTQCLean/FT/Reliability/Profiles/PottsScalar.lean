/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Profiles.TangentArc

/-!
# An interpolant for the depolarizing entropy profile

We construct a twice continuously differentiable interpolant for the
supporting lines of the depolarizing entropy profile. Its second derivative
multiplied by the variable is increasing. All logarithms are natural.
-/

open Real Set

namespace Reliability.Potts

noncomputable section

/-- Relative entropy integrand with its affine part removed. -/
def phi (x : ℝ) : ℝ := x * log x - x + 1

/-- Information deficit for the two-level spectrum of index 1 + k. -/
def deficit (k x : ℝ) : ℝ :=
  (phi (1 + k * x) + k * phi (1 - x)) / (1 + k)

/-- Difference between the proposed line and the contracted entropy deficit. -/
def gap (r a b y : ℝ) : ℝ :=
  a * phi (1 + y) - phi (1 + r * y) + b

theorem phi_continuous : Continuous phi :=
  (continuous_mul_log.sub continuous_id').add continuous_const

theorem phi_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt phi (log x) x := by
  unfold phi
  simpa only [add_sub_cancel_right] using
    (((hasDerivAt_mul_log hx).fun_sub (hasDerivAt_id' x)).add_const 1)

private theorem affine_pos {q x : ℝ} (hq : -1 ≤ q) (hx : x ∈ Ico (0 : ℝ) 1) :
    0 < 1 + q * x := by
  linarith [mul_le_mul_of_nonneg_right hq hx.1, hx.2]

private theorem scaled_pos {q r x : ℝ} (hq : -1 ≤ q) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) : 0 < 1 + r * (q * x) := by
  rw [← mul_assoc]
  apply affine_pos _ hx
  linarith [mul_le_mul_of_nonneg_left hq hr.1.le, hr.2]

private def curvature (q r a x : ℝ) : ℝ :=
  q * (r ^ 2 / (1 + r * (q * x)) - a / (1 + q * x))

private def side (q r a b : ℝ) (hq : -1 ≤ q) (hq' : q ≠ 0)
    (hr : r ∈ Ioo (0 : ℝ) 1) : Arc where
  val x := -gap r a b (q * x) / q
  slope x := r * log (1 + r * (q * x)) - a * log (1 + q * x)
  curv := curvature q r a
  hasSlope x hx := by
    have hu := (affine_pos hq hx).ne'
    have hv := (scaled_pos hq hr hx).ne'
    have ht : HasDerivAt (fun y ↦ q * y) q x := by
      simpa using (hasDerivAt_id' x).const_mul q
    have hf := (phi_deriv hu).comp x (ht.const_add 1)
    have hg := (phi_deriv hv).comp x ((ht.const_mul r).const_add 1)
    convert ((((hf.const_mul a).fun_sub hg).add_const b).neg.div_const q) using 1
    · rfl
    field_simp
    ring
  hasCurv x hx := by
    have ht : HasDerivAt (fun y ↦ q * y) q x := by
      simpa using (hasDerivAt_id' x).const_mul q
    have hf := (ht.const_add 1).log (affine_pos hq hx).ne'
    have hg := ((ht.const_mul r).const_add 1).log (scaled_pos hq hr hx).ne'
    convert (hg.const_mul r).fun_sub (hf.const_mul a) using 1
    unfold curvature
    ring
  cont x hx := by
    have ht : ContinuousAt (fun y ↦ q * y) x := continuousAt_const.mul continuousAt_id
    exact continuousAt_const.mul
      ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul ht))
        (scaled_pos hq hr hx).ne').sub
        (continuousAt_const.div (continuousAt_const.add ht) (affine_pos hq hx).ne'))
  edge := by
    have hu : ContinuousAt (fun x ↦ phi (1 + q * x)) 1 :=
      phi_continuous.continuousAt.comp (f := fun x ↦ 1 + q * x) (by fun_prop)
    have hv : ContinuousAt (fun x ↦ phi (1 + r * (q * x))) 1 :=
      phi_continuous.continuousAt.comp (f := fun x ↦ 1 + r * (q * x)) (by fun_prop)
    unfold gap
    exact (((continuousAt_const.mul hu).sub hv).add continuousAt_const).neg.div_const q


private def numerator (q r a x : ℝ) : ℝ :=
  q * (r ^ 2 - a) + q ^ 2 * r * (r - a) * x

private theorem curvature_eq {q r x : ℝ} (a : ℝ) (hq : -1 ≤ q)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) :
    curvature q r a x =
      numerator q r a x / ((1 + r * (q * x)) * (1 + q * x)) := by
  have hu := affine_pos hq hx
  have hv := scaled_pos hq hr hx
  unfold curvature numerator
  generalize he : 1 + r * (q * x) = w at hv ⊢
  field_simp
  subst w
  ring

private theorem rises {q r a s : ℝ} (b : ℝ) (hq : -1 ≤ q) (hq' : q ≠ 0)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hs : 0 ≤ s)
    (hen : 0 ≤ numerator q r a s) : (side q r a b hq hq' hr).Rising s := by
  intro x hx y hy hxy
  have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hx.1, hx.2⟩
  have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hy.1, hy.2⟩
  have hux := affine_pos hq hx'
  have hvx := scaled_pos hq hr hx'
  have huy := affine_pos hq hy'
  have hvy := scaled_pos hq hr hy'
  have hx0 : 0 ≤ q ^ 2 * r * (r - a) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (sub_nonneg.mpr ha.2.le)
  have hc : 0 ≤ curvature q r a x := by
    rw [curvature_eq a hq hr hx']
    exact div_nonneg (hen.trans (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hx0) _))
      (mul_pos hvx hux).le
  change x * curvature q r a x ≤ y * curvature q r a y
  apply sub_nonneg.mp
  rw [show y * curvature q r a y - x * curvature q r a x =
      (y - x) / (1 + r * (q * y)) * (curvature q r a x +
        q ^ 2 * a * (1 - r) * y / ((1 + q * x) * (1 + q * y))) by
    unfold curvature
    generalize he : 1 + r * (q * x) = u at hvx ⊢
    generalize hf : 1 + r * (q * y) = v at hvy ⊢
    generalize hg : 1 + q * x = w at hux ⊢
    generalize hh : 1 + q * y = z at huy ⊢
    field_simp
    subst u v w z
    ring]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hxy) hvy.le)
    (add_nonneg hc (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha.1.le)
        (sub_nonneg.mpr hr.2.le)) hy'.1) (mul_pos hux huy).le))



private def quad (k r a x : ℝ) : ℝ :=
  a - r ^ 2 + (k - 1) * r * (a - r) * x + k * r ^ 2 * (1 - a) * x ^ 2

private theorem mul_nonpos_left {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a * b ≤ 0 ↔ b ≤ 0 := by
  simpa using (mul_le_mul_iff_right₀ ha (b := b) (c := (0 : ℝ)))

private theorem div_nonneg_right {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 ≤ b / a ↔ 0 ≤ b := by
  rw [le_div_iff₀ ha, zero_mul]

private theorem quad_between {k r a x y z : ℝ} (hk : 0 ≤ k) (ha : a ≤ 1)
    (hxy : x ≤ y) (hyz : y ≤ z) (hx : quad k r a x ≤ 0) (hz : quad k r a z ≤ 0) :
    quad k r a y ≤ 0 := by
  rcases (hxy.trans hyz).eq_or_lt with he | he
  · rw [← le_antisymm hxy (hyz.trans he.ge)]
    exact hx
  have hxz := sub_pos.mpr he
  have h₁ := sub_nonneg.mpr hxy
  have h₂ := sub_nonneg.mpr hyz
  apply (mul_nonpos_left hxz _).mp
  rw [show (z - x) * quad k r a y =
      (z - y) * quad k r a x + (y - x) * quad k r a z -
        k * r ^ 2 * (1 - a) * (y - x) * (z - y) * (z - x) by unfold quad; ring]
  apply sub_nonpos.mpr
  exact le_trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₂ hx)
      (mul_nonpos_of_nonneg_of_nonpos h₁ hz))
    (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hk (sq_nonneg _)) (sub_nonneg.mpr ha)) h₁) h₂) hxz.le)

private theorem curv_le {k r x : ℝ} (a : ℝ) (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) :
    curvature (-1) r a x ≤ curvature k r a x ↔ quad k r a x ≤ 0 := by
  have hu := affine_pos (q := -1) le_rfl hx
  have hv := scaled_pos (q := -1) le_rfl hr hx
  have hw := affine_pos (q := k) (by linarith) hx
  have hz := scaled_pos (q := k) (by linarith) hr hx
  rw [curvature_eq a le_rfl hr hx, curvature_eq a (show -1 ≤ k by linarith) hr hx]
  rw [div_le_div_iff₀ (mul_pos hv hu) (mul_pos hz hw), ← sub_nonpos]
  have he : 0 < 1 + k := by linarith
  rw [← mul_nonpos_left he (quad k r a x)]
  rw [show numerator (-1) r a x * ((1 + r * (k * x)) * (1 + k * x)) -
      numerator k r a x * ((1 + r * (-1 * x)) * (1 + -1 * x)) = (1 + k) * quad k r a x by
    unfold numerator quad
    ring]

private theorem rises_either {k r a s : ℝ} (b : ℝ) (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : curvature (-1) r a s = curvature k r a s) :
    let d := side (-1) r a b le_rfl (by norm_num) hr
    let u := side k r a b (by linarith) (by linarith) hr
    (d.Rising 0 ∧ u.Rising s) ∨ (u.Rising 0 ∧ d.Rising s) := by
  have hk' : -1 ≤ k := by linarith
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hn : 0 ≤ numerator (-1) r a s ↔ 0 ≤ numerator k r a s := by
    rw [curvature_eq a le_rfl hr hs', curvature_eq a hk' hr hs'] at he
    have hu := mul_pos (scaled_pos (q := -1) le_rfl hr hs') (affine_pos le_rfl hs')
    have hv := mul_pos (scaled_pos hk' hr hs') (affine_pos hk' hs')
    rw [← div_nonneg_right hu _, he, div_nonneg_right hv]
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg k) hr.1.le)
    (sub_nonneg.mpr ha.2.le)
  rcases le_total (r ^ 2) a with hl | hl
  · left
    refine ⟨rises b _ _ hr ha le_rfl ?_, rises b _ _ hr ha hs.1.le (hn.mp ?_)⟩
    · simp [numerator, hl]
    · simp only [numerator, neg_sq, one_pow, one_mul]
      linarith [mul_nonneg (mul_nonneg hr.1.le (sub_nonneg.mpr ha.2.le)) hs.1.le]
  right
  have h₂ := mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hl)
  refine ⟨rises b _ _ hr ha le_rfl ?_, rises b _ _ hr ha hs.1.le (hn.mpr ?_)⟩
  · simpa only [numerator, mul_zero, add_zero] using h₂
  · exact add_nonneg h₂ (mul_nonneg h₁ hs.1.le)



private def upper (r a b : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Arc :=
  side (-1) r a b le_rfl (by norm_num) hr

private def lower (k r a b : ℝ) (hk : 1 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1) : Arc :=
  side k r a b (by linarith) (by linarith) hr

private def diff (k r a b : ℝ) (hk : 1 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1) : Arc :=
  (upper r a b hr).shift 1 (lower k r a b hk hr)

private theorem diff_val {k r : ℝ} (a b x : ℝ) (hk : 1 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (diff k r a b hk hr).val x = (1 + k) / k * (b - (deficit k (r * x) - a * deficit k x)) := by
  have hk' : 0 < k := by linarith
  have he : 0 < 1 + k := by linarith
  simp only [diff, upper, lower, side, Arc.shift, gap, deficit, neg_one_mul, mul_neg,
    ← sub_eq_add_neg, mul_left_comm r k x]
  field_simp
  ring

private theorem diff_curv {k r x : ℝ} (a b : ℝ) (hk : 1 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (diff k r a b hk hr).curv x ≤ 0 ↔ quad k r a x ≤ 0 := by
  simp only [diff, upper, lower, side, Arc.shift, one_mul, sub_nonpos]
  exact curv_le a hk hr hx

private theorem edge_slope {k r a : ℝ} (b : ℝ) (hk : 1 ≤ k) (hr : r ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Ioo 0 r) :
    ∃ w ∈ Ico (0 : ℝ) 1, ∀ x ∈ Ioo w 1, 0 < (diff k r a b hk hr).slope x := by
  let c := r * (log (1 - r) - log (1 + k)) / a
  let d := min 1 (Real.exp c)
  have hd : 0 < d := lt_min one_pos (exp_pos c)
  have hw : 0 ≤ 1 - d := sub_nonneg.mpr (min_le_left _ _)
  refine ⟨1 - d, ⟨hw, sub_lt_self _ hd⟩, ?_⟩
  intro x hx
  have h₀ := hw.trans hx.1.le
  have h₁ : 1 - x < Real.exp c :=
    (show 1 - x < d by linarith [hx.1]).trans_le (min_le_right _ _)
  have h₂ : log (1 - x) < c := (Real.log_lt_iff_lt_exp (sub_pos.mpr hx.2)).mpr h₁
  have h₃ := (lt_div_iff₀ ha.1).mp h₂
  have h₄ : log (1 - r) ≤ log (1 - r * x) :=
    log_le_log (sub_pos.mpr hr.2) (sub_le_sub_left (mul_le_of_le_one_right hr.1.le hx.2.le) 1)
  have hk0 : 0 ≤ k := by linarith
  have h₅ := log_nonneg (show 1 ≤ 1 + k * x from le_add_of_nonneg_right (mul_nonneg hk0 h₀))
  have h₆ : log (1 + r * (k * x)) ≤ log (1 + k) := by
    apply log_le_log (by have := hr.1; positivity)
    linarith [(mul_le_of_le_one_left (mul_nonneg hk0 h₀) hr.2.le).trans
      (mul_le_of_le_one_right hk0 hx.2.le)]
  simp only [diff, upper, lower, Arc.shift, side, neg_one_mul, mul_neg, ← sub_eq_add_neg]
  linarith [mul_nonneg ha.1.le h₅, mul_le_mul_of_nonneg_left h₄ hr.1.le,
    mul_le_mul_of_nonneg_left h₆ hr.1.le]



/-- The intercept on the two-level family at a given slope. -/
def IsIntercept (k r a b : ℝ) : Prop :=
  IsGreatest ((fun x ↦ deficit k (r * x) - a * deficit k x) '' Icc (0 : ℝ) 1) b

theorem exists_intercept (k r a : ℝ) : ∃ b, IsIntercept k r a b := by
  have hc : Continuous (deficit k) := by
    unfold deficit
    exact ((phi_continuous.comp (f := fun x ↦ 1 + k * x) (by fun_prop)).add
      (continuous_const.mul (phi_continuous.comp (f := fun x ↦ 1 - x) (by fun_prop)))).div_const _
  exact (isCompact_Icc.image ((hc.comp (f := fun x ↦ r * x) (by fun_prop)).sub
    (continuous_const (y := a) |>.mul hc))).exists_isGreatest
      ((nonempty_Icc.mpr zero_le_one).image _)

private theorem valley {k r a b : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hb : 0 < b) (hi : IsIntercept k r a b) :
    (diff k r a b hk hr).Valley := by
  let f := diff k r a b hk hr
  have h₀ : 0 < k := by linarith
  have h₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f.val x := by
    intro x hx
    dsimp [f]
    rw [diff_val a b x hk hr]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hi.2 ⟨x, hx, rfl⟩))
  have hs : 0 < f.val 0 := by
    dsimp [f]
    rw [diff_val a b 0 hk hr]
    have hz : deficit k 0 = 0 := by simp [deficit, phi]
    rw [mul_zero, hz, mul_zero, sub_zero, sub_zero]
    positivity
  refine ⟨h₁, hs, by simp [diff, upper, lower, side, Arc.shift], ?_, ?_⟩
  · obtain ⟨z, hz, he⟩ := hi.1
    dsimp only at he
    have hz' : f.val z = 0 := by
      dsimp [f]
      rw [diff_val a b z hk hr, he, sub_self, mul_zero]
    have hz0 := hz.1.lt_of_ne (by rintro rfl; exact hs.ne hz'.symm)
    refine ⟨z, ⟨hz0, hz.2.lt_of_ne ?_⟩, hz'⟩
    intro hz1
    subst z
    obtain ⟨w, hw, hder⟩ := edge_slope b hk hr ha
    have hcont : ContinuousOn f.val (Icc w 1) := by
      intro x hx
      rcases hx.2.eq_or_lt with h | h
      · subst x
        exact f.edge.continuousWithinAt
      exact (f.hasSlope x ⟨hw.1.trans hx.1, h⟩).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope f.val f.slope hw.2 hcont
      (fun x hx ↦ f.hasSlope x ⟨hw.1.trans hx.1.le, hx.2⟩)
    have hpos : 0 < f.slope x := hder x hx
    rw [hx', hz'] at hpos
    exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h₁ w (Ico_subset_Icc_self hw))) (sub_nonneg.mpr hw.2.le))
  · intro x y z hx hxy hyz hz hx' hz'
    exact (diff_curv a b hk hr ⟨hx.trans hxy, hyz.trans_lt hz⟩).mpr
      (quad_between h₀.le (ha.2.trans hr.2).le hxy hyz
        ((diff_curv a b hk hr ⟨hx, (hxy.trans hyz).trans_lt hz⟩).mp hx')
        ((diff_curv a b hk hr ⟨(hx.trans hxy).trans hyz, hz⟩).mp hz'))

/-- Scalar interpolation lemma for the complete depolarizing entropy profile.
The index is 1 + k. The intercept of the line of slope a must be positive.
The two inequalities include the endpoint corresponding to a zero eigenvalue. -/
theorem envelope_pos {k r a b : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hb : 0 < b) (hi : IsIntercept k r a b) :
    ∃ j : Arc, j.val 0 = 0 ∧ j.Rising 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, -gap r a b (k * x) / k ≤ j.val x ∧ j.val x ≤ gap r a b (-x) := by
  have hk0 : 0 < k := by linarith
  have hd : 0 ≤ (upper r a b hr).val 0 := by simp [upper, side, gap, phi, hb.le]
  have hu : (lower k r a b hk hr).val 0 ≤ 0 := by
    simpa [lower, side, gap, phi] using
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hk0.le)
  obtain ⟨j, hj⟩ := Arc.interpolate hd hu (valley hk hr ha hb hi)
    (fun s hs he ↦ rises_either b hk hr ha hs he)
  refine ⟨j, hj.start, hj.rising, fun x hx ↦ ⟨hj.lower x hx, ?_⟩⟩
  simpa [upper, side] using hj.upper x hx



/-- The intercept is nonnegative, by the tracial point. -/
theorem IsIntercept.nonneg {k r a b : ℝ} (hi : IsIntercept k r a b) : 0 ≤ b := by
  have he : deficit k (r * 0) - a * deficit k 0 ≤ b := hi.2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  simpa [deficit, phi] using he

/-- Scalar interpolation including the supporting line through the origin. -/
theorem envelope {k r a b : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hi : IsIntercept k r a b) :
    ∃ j : Arc, j.val 0 = 0 ∧ j.Rising 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, -gap r a b (k * x) / k ≤ j.val x ∧ j.val x ≤ gap r a b (-x) := by
  rcases hi.nonneg.eq_or_lt with he | hb
  · subst b
    have hk0 : 0 < k := by linarith
    have h : ∀ x ∈ Icc (0 : ℝ) 1, -gap r a 0 (k * x) / k ≤ gap r a 0 (-x) := by
      intro x hx
      have hd : 0 ≤ (diff k r a 0 hk hr).val x := by
        rw [diff_val a 0 x hk hr]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (hi.2 ⟨x, hx, rfl⟩))
      simpa [diff, upper, lower, Arc.shift, side, sub_nonneg] using hd
    rcases le_total (r ^ 2) a with hl | hl
    · refine ⟨upper r a 0 hr, by simp [upper, side, gap, phi],
        rises 0 _ _ hr ha le_rfl ?_, ?_⟩
      · simp [numerator, hl]
      intro x hx
      simpa [upper, side] using And.intro (h x hx) (le_refl (gap r a 0 (-x)))
    refine ⟨lower k r a 0 hk hr, by simp [lower, side, gap, phi],
      rises 0 _ _ hr ha le_rfl ?_, fun x hx ↦ ⟨le_rfl, h x hx⟩⟩
    simpa only [numerator, mul_zero, add_zero] using mul_nonneg hk0.le (sub_nonneg.mpr hl)
  exact envelope_pos hk hr ha hb hi


end

end Reliability.Potts
