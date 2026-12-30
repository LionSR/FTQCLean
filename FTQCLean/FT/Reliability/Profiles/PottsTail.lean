/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Profiles.PottsScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated tails and supporting lines

A comparison of integrated tails against the reciprocal weight passes to
every interpolant with increasing weighted curvature. Applied to the two
deviations from the mean, this gives the supporting line for every compactly
supported law satisfying the lower-tail inequality of Gao and Zhao
(arXiv:2608.19685, (3.6)).
The matrix representation and that comparison are external to this module.
-/

open Set MeasureTheory Filter Topology

namespace Reliability.Potts

noncomputable section

/-- A comparison after integration against reciprocal distance from the origin. -/
def Tail (g : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) u, 0 ≤ ∫ s in t..u, g s / s

theorem Tail.transfer {g : ℝ → ℝ} {u : ℝ} (ht : Tail g u) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hg : Continuous g) {j : Arc} (hj : j.Rising 0) :
    0 ≤ ∫ s in (0 : ℝ)..u, g s * j.curv s := by
  have hci : IntegrableOn (fun s ↦ g s * j.curv s) (uIcc 0 u) volume := by
    rw [uIcc_of_le hu.1.le]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact hg.continuousOn.mul fun x hx ↦
      (j.cont x ⟨hx.1, hx.2.trans_lt hu.2⟩).continuousWithinAt
  have hc := intervalIntegral.continuousOn_primitive_interval_left hci
  rw [uIcc_of_le hu.1.le] at hc
  have hf : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 u] (0 : ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT hu.1) Ioc_subset_Icc_self))
  apply ge_of_tendsto ((hc 0 ⟨le_rfl, hu.1.le⟩).mono_left hf)
  filter_upwards [Ioc_mem_nhdsGT hu.1] with t ht'
  have hm : MonotoneOn (fun s ↦ s * j.curv s) (Icc t u) :=
    hj.mono (fun _ hx ↦ ⟨ht'.1.le.trans hx.1, hx.2.trans_lt hu.2⟩)
  have hn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ s * j.curv s := by
    intro s hs
    simpa using (show 0 * j.curv 0 ≤ s * j.curv s from hj ⟨le_rfl, zero_lt_one⟩ hs hs.1)
  have hi : IntervalIntegrable (fun s ↦ g s / s) volume t u := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht'.2
    exact hg.continuousOn.div continuousOn_id (fun _ hx ↦ (ht'.1.trans_le hx.1).ne')
  obtain ⟨w, hw, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    ht'.2 (hn t ⟨ht'.1.le, ht'.2.trans_lt hu.2⟩) hm hi
  have he' : (∫ s in t..u, g s * j.curv s) =
      ∫ s in t..u, s * j.curv s * (g s / s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht'.2]
    intro s hs
    have := ht'.1.trans_le hs.1
    dsimp only
    field_simp
  rw [he', he]
  exact mul_nonneg (hn u ⟨hu.1.le, hu.2⟩) (ht w ⟨ht'.1.trans_le hw.1, hw.2⟩)

/-- The excess above a moving threshold. -/
def excess (v s : ℝ) : ℝ := max (v - s) 0

private theorem peak_cont (j : Arc) {u : ℝ} (hu : u < 1) (v : ℝ) :
    ContinuousOn (fun s ↦ excess v s * j.curv s) (Icc 0 u) := by
  have hv : Continuous (excess v) := by unfold excess; fun_prop
  exact hv.continuousOn.mul fun s hs ↦
    (j.cont s ⟨hs.1, hs.2.trans_lt hu⟩).continuousWithinAt

theorem Arc.remainder {u v : ℝ} (j : Arc) (hu : u < 1) (hv : v ∈ Icc (0 : ℝ) u) :
    (∫ s in (0 : ℝ)..u, excess v s * j.curv s) =
      j.val v - (j.val 0 + v * j.slope 0) := by
  have hc := peak_cont j hu v
  have h₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hv.1
    (hc.mono (Icc_subset_Icc_right hv.2))
  have h₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hv.2
    (hc.mono (Icc_subset_Icc_left hv.1))
  have hzero : (∫ s in v..u, excess v s * j.curv s) = 0 := by
    rw [← intervalIntegral.integral_zero (a := v) (b := u) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.2]
    intro s hs
    simp [excess, sub_nonpos.mpr hs.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hzero, add_zero]
  let f := fun s ↦ j.val s + (v - s) * j.slope s
  suffices h : (∫ s in (0 : ℝ)..v, excess v s * j.curv s) = f v - f 0 by simpa [f] using h
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ h₁
  rw [uIcc_of_le hv.1]
  intro s hs
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, (hs.2.trans hv.2).trans_lt hu⟩
  have ht := ((hasDerivAt_id' s).const_sub v).mul (j.hasCurv s hs')
  have hf := (j.hasSlope s hs').fun_add ht
  rw [show excess v s * j.curv s =
    j.slope s + (-1 * j.slope s + (v - s) * j.curv s) by
      rw [excess, max_eq_left (sub_nonneg.mpr hs.2)]; ring]
  exact hf


variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X] {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Difference of the two expected excesses, with the second given weight k. -/
def flux (μ : Measure X) (k : ℝ) (v w : X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, excess (v x) s - k * excess (w x) s ∂μ

omit [T2Space X] [SecondCountableTopology X] in
private theorem flux_cont (μ : Measure X) [IsProbabilityMeasure μ] (k : ℝ)
    {v w : X → ℝ} (hv : Continuous v) (hw : Continuous w) :
    Continuous (flux μ k v w) := by
  let f := fun (s : ℝ) (x : X) ↦ excess (v x) s - k * excess (w x) s
  have hc : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry excess
    fun_prop
  unfold flux
  simpa only [f, setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ)

private theorem flux_swap {u k : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (j : Arc)
    {v w : X → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hv' : ∀ x, v x ∈ Icc (0 : ℝ) u) (hw' : ∀ x, w x ∈ Icc (0 : ℝ) u) :
    (∫ s in (0 : ℝ)..u, flux μ k v w s * j.curv s) =
      ∫ x, (j.val (v x) - (j.val 0 + v x * j.slope 0)) -
        k * (j.val (w x) - (j.val 0 + w x * j.slope 0)) ∂μ := by
  let f := fun (s : ℝ) (x : X) ↦ (excess (v x) s - k * excess (w x) s) * j.curv s
  have hc : ContinuousOn (Function.uncurry f) (Icc 0 u ×ˢ univ) := by
    have hg : Continuous (fun p : ℝ × X ↦ excess (v p.2) p.1 - k * excess (w p.2) p.1) := by
      unfold excess
      fun_prop
    exact hg.continuousOn.mul fun p hp ↦
      ((j.cont p.1 ⟨hp.1.1, hp.1.2.trans_lt hu.2⟩).comp
        (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have hi : IntegrableOn (Function.uncurry f) (uIoc 0 u ×ˢ univ) (volume.prod μ) := by
    rw [uIoc_of_le hu.1.le]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self (Subset.refl _))
  have hi' : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 u)).prod μ) := by
    unfold IntegrableOn at hi
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at hi
  calc
    _ = ∫ s in (0 : ℝ)..u, ∫ x, f s x ∂μ := by
      simp only [f, integral_mul_const, flux]
    _ = ∫ x, (∫ s in (0 : ℝ)..u, f s x) ∂μ := intervalIntegral_integral_swap hi'
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have h₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hu.1.le
        (peak_cont j hu.2 (v x))
      have h₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hu.1.le
        (peak_cont j hu.2 (w x))
      simp only [f, sub_mul, mul_assoc]
      rw [intervalIntegral.integral_sub h₁ (h₂.const_mul k),
        intervalIntegral.integral_const_mul, j.remainder hu.2 (hv' x), j.remainder hu.2 (hw' x)]



/-- The imbalance in the two tails of a centered variable, with scale k. -/
def skew (μ : Measure X) (k : ℝ) (y : X → ℝ) : ℝ → ℝ :=
  flux μ k (fun x ↦ max (-y x) 0) (fun x ↦ max (y x) 0 / k)

private theorem compare {j : Arc} {r a b k : ℝ} (hk : 0 < k)
    (hj : j.val 0 = 0)
    (he : ∀ x ∈ Icc (0 : ℝ) 1, -gap r a b (k * x) / k ≤ j.val x ∧
      j.val x ≤ gap r a b (-x)) (y : ℝ) (hv : max (-y) 0 ∈ Icc (0 : ℝ) 1)
    (hw : max y 0 / k ∈ Icc (0 : ℝ) 1) :
    (j.val (max (-y) 0) - (j.val 0 + max (-y) 0 * j.slope 0)) -
      k * (j.val (max y 0 / k) - (j.val 0 + (max y 0 / k) * j.slope 0)) ≤
        gap r a b y + y * j.slope 0 := by
  rcases le_total y 0 with hy | hy
  · have ht := (he _ hv).2
    rw [max_eq_left (neg_nonneg.mpr hy), neg_neg] at ht
    rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy, zero_div, hj]
    linarith
  have ht := (div_le_iff₀ hk).mp (he _ hw).1
  rw [max_eq_left hy, mul_div_cancel₀ _ hk.ne'] at ht
  rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), hj]
  rw [show k * (j.val (y / k) - (0 + y / k * j.slope 0)) =
      j.val (y / k) * k - y * j.slope 0 by field_simp; ring]
  linarith

omit [SecondCountableTopology X] in
private theorem int_of_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

omit [SecondCountableTopology X] in
private theorem int_arc {u : ℝ} (hu : u < 1) (j : Arc)
    {v : X → ℝ} (hv : Continuous v) (hv' : ∀ x, v x ∈ Icc (0 : ℝ) u) :
    Integrable (fun x ↦ j.val (v x) - (j.val 0 + v x * j.slope 0)) μ := by
  have hvj : Continuous (fun x ↦ j.val (v x)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (j.hasSlope _ ⟨(hv' x).1, (hv' x).2.trans_lt hu⟩).continuousAt.comp
      (f := v) hv.continuousAt
  exact int_of_cont (hvj.sub (continuous_const.add (hv.mul continuous_const)))

/-- Supporting line for a compactly supported centered law. The variable y is
the likelihood variable minus one. The assumption on skew is the lower-tail
direction of (3.6) of Gao and Zhao after exchanging the two integrals. -/
theorem interior_line {k r a b u : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r) (hi : IsIntercept k r a b)
    (hu : u ∈ Ioo (0 : ℝ) 1) {y : X → ℝ} (hy : Continuous y)
    (hs : ∀ x, y x ∈ Icc (-u) (k * u)) (hm : ∫ x, y x ∂μ = 0)
    (ht : Tail (skew μ k y) u) :
    (∫ x, phi (1 + r * y x) ∂μ) ≤ a * (∫ x, phi (1 + y x) ∂μ) + b := by
  obtain ⟨j, hj, hj', he⟩ := envelope hk hr ha hi
  have hk0 : 0 < k := by linarith
  let v := fun x ↦ max (-y x) 0
  let w := fun x ↦ max (y x) 0 / k
  have hv : Continuous v := hy.neg.max continuous_const
  have hw : Continuous w := (hy.max continuous_const).div_const k
  have hv' : ∀ x, v x ∈ Icc (0 : ℝ) u := fun x ↦
    ⟨le_max_right _ _, max_le (by linarith [(hs x).1]) hu.1.le⟩
  have hw' : ∀ x, w x ∈ Icc (0 : ℝ) u := by
    intro x
    refine ⟨div_nonneg (le_max_right _ _) hk0.le, (div_le_iff₀ hk0).mpr ?_⟩
    rw [mul_comm]
    exact max_le (hs x).2 (mul_nonneg hk0.le hu.1.le)
  have h₀ : 0 ≤ ∫ s in (0 : ℝ)..u, flux μ k v w s * j.curv s :=
    ht.transfer hu (flux_cont μ k hv hw) hj'
  rw [flux_swap hu j hv hw hv' hw'] at h₀
  have h₁ : Integrable (fun x ↦ phi (1 + y x)) μ :=
    int_of_cont (phi_continuous.comp (continuous_const.add hy))
  have h₂ : Integrable (fun x ↦ phi (1 + r * y x)) μ :=
    int_of_cont (phi_continuous.comp (continuous_const.add (continuous_const.mul hy)))
  have h₃ : Integrable (gap r a b ∘ y) μ :=
    ((h₁.const_mul a).sub h₂).add (integrable_const b)
  have h₄ := (int_of_cont (μ := μ) hy).mul_const (j.slope 0)
  have h₅ : 0 ≤ ∫ x, gap r a b (y x) + y x * j.slope 0 ∂μ := by
    refine h₀.trans (integral_mono ((int_arc hu.2 j hv hv').sub
      ((int_arc hu.2 j hw hw').const_mul k)) (h₃.add h₄) ?_)
    intro x
    exact compare hk0 hj he (y x) ⟨(hv' x).1, (hv' x).2.trans hu.2.le⟩
      ⟨(hw' x).1, (hw' x).2.trans hu.2.le⟩
  change Integrable (fun x ↦ gap r a b (y x)) μ at h₃
  rw [integral_add h₃ h₄, integral_mul_const, hm, zero_mul, add_zero] at h₅
  unfold gap at h₅
  have h₆ : Integrable (fun x ↦ a * phi (1 + y x) - phi (1 + r * y x)) μ :=
    (h₁.const_mul a).sub h₂
  rw [integral_add h₆ (integrable_const b),
    integral_sub (h₁.const_mul a) h₂, integral_const_mul, integral_const,
    probReal_univ, one_smul] at h₅
  linarith



omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem skew_scale {u : ℝ} (hu : 0 < u) (k s : ℝ) (y : X → ℝ) :
    skew μ k (fun x ↦ u * y x) s = u * skew μ k y (s / u) := by
  have he : ∀ t, excess (u * t) s = u * excess t (s / u) := by
    intro t
    rw [excess, excess, mul_max_of_nonneg _ _ hu.le, mul_sub, mul_div_cancel₀ _ hu.ne', mul_zero]
  have hm : ∀ t, max (u * t) 0 = u * max t 0 := by
    intro t
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero]
  unfold skew flux
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_neg, hm, hm, mul_div_assoc, he, he]
  ring

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem Tail.scale {k u : ℝ} {y : X → ℝ} (ht : Tail (skew μ k y) 1) (hu : 0 < u) :
    Tail (skew μ k (fun x ↦ u * y x)) u := by
  intro t hh
  let g := fun s ↦ skew μ k y s / s
  have he : (∫ s in t..u, skew μ k (fun x ↦ u * y x) s / s) =
      ∫ s in t..u, g (s / u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.2]
    intro s hs
    have := hh.1.trans_le hs.1
    dsimp only [g]
    rw [skew_scale hu]
    field_simp
  rw [he, intervalIntegral.integral_comp_div g hu.ne', div_self hu.ne', smul_eq_mul]
  exact mul_nonneg hu.le (ht _ ⟨div_pos hh.1 hu, (div_le_one hu).mpr hh.2⟩)

omit [T2Space X] [SecondCountableTopology X] in
private theorem expect_cont {y : X → ℝ} (hy : Continuous y) (r : ℝ) :
    Continuous (fun t ↦ ∫ x, phi (1 + r * (t * y x)) ∂μ) := by
  let f := fun t x ↦ phi (1 + r * (t * y x))
  have h : Continuous (Function.uncurry f) :=
    phi_continuous.comp (f := fun z : ℝ × X ↦ 1 + r * (z.1 * y z.2)) (by fun_prop)
  simpa only [setIntegral_univ, f] using
    (continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ)

/-- Every supporting line with slope strictly between zero and the multiplier
extends from the two-level family to the entire class of centered laws obeying
the integrated tail bound. This includes the extremal endpoints of the support. -/
theorem supporting_line {k r a b : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 r)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, deficit k (r * z) ≤ a * deficit k z + b)
    {y : X → ℝ} (hy : Continuous y) (hs : ∀ x, y x ∈ Icc (-1) k)
    (hm : ∫ x, y x ∂μ = 0) (ht : Tail (skew μ k y) 1) :
    (∫ x, phi (1 + r * y x) ∂μ) ≤ a * (∫ x, phi (1 + y x) ∂μ) + b := by
  obtain ⟨c, hc⟩ := exists_intercept k r a
  have hcb : c ≤ b := by
    obtain ⟨z, hz, he⟩ := hc.1
    dsimp only at he
    linarith [hb z hz]
  have h₁ := (expect_cont (μ := μ) hy r).continuousAt (x := 1)
  have h₂ := (expect_cont (μ := μ) hy 1).continuousAt (x := 1)
  have h₃ := (h₁.sub ((continuousAt_const (y := a)).mul h₂)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  suffices hh : (∫ x, phi (1 + r * y x) ∂μ) - a * (∫ x, phi (1 + y x) ∂μ) ≤ c by
    linarith
  have hlim := le_of_tendsto h₃ (b := c)
  simp only [Pi.sub_apply, Pi.mul_apply, one_mul] at hlim
  apply hlim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t h₀
  have hmean : ∫ x, t * y x ∂μ = 0 := by rw [integral_const_mul, hm, mul_zero]
  have h' := interior_line (y := fun x ↦ t * y x) hk hr ha hc h₀ (continuous_const.mul hy)
    (fun x ↦ ⟨by linarith [mul_le_mul_of_nonneg_left (hs x).1 h₀.1.le],
      by linarith [mul_le_mul_of_nonneg_left (hs x).2 h₀.1.le]⟩) hmean (ht.scale h₀.1)
  linarith


end

end Reliability.Potts
