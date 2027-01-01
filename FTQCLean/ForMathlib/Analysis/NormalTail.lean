/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.FiniteCLT
import Mathlib.Probability.CDF

/-!
# Normal tails and moving thresholds for finite product tables

The upper normal quantile `z` is defined by `Pr[Z > z] = ε`. No
continuity assumption about the finite laws is needed for the limit.
-/

open MeasureTheory ProbabilityTheory Filter Finset ProductCoupling
open scoped Real ENNReal Topology

namespace FiniteCLT

noncomputable section

/-- Upper tail of the standard normal law. -/
def upper (t : ℝ) := (gaussianReal 0 1).real (Set.Ioi t)

theorem upper_eq (t : ℝ) : upper t = 1 - cdf (gaussianReal 0 1) t := by
  rw [upper,cdf_eq_real,← Set.compl_Iic,measureReal_compl measurableSet_Iic]
  simp

theorem upper_continuous : Continuous upper := by
  let μ := gaussianReal 0 1
  let g (t : ℝ) := (Set.Ioi t).indicator (1 : ℝ → ℝ)
  have he (t : ℝ) : upper t = ∫ u, g t u ∂μ := (integral_indicator_one measurableSet_Ioi).symm
  rw [funext he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  change Tendsto (fun y => ∫ u, g y u ∂μ) (𝓝 t) (𝓝 (∫ u, g t u ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun y =>
      (measurable_one.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun u => ?_) (integrable_const _) ?_
  · by_cases hy : y < u <;> simp [g,hy]
  have hn : ∀ᵐ u ∂μ, u ≠ t := by
    rw [ae_iff]
    simpa [μ] using
      (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton t
  filter_upwards [hn] with u hu
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hu with h|h
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [g,not_lt.mpr hy.le,not_lt.mpr h.le]
  filter_upwards [gt_mem_nhds h] with y hy
  simp [g,hy,h]

theorem upper_strict : StrictAnti upper := by
  intro a b hab
  have hv : (gaussianReal 0 1).real (Set.Ioc a b) ≠ 0 := by
    rw [measureReal_ne_zero_iff]
    intro h
    have hh := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hh
  have hp : 0 < (gaussianReal 0 1).real (Set.Ioc a b) :=
    lt_of_le_of_ne measureReal_nonneg hv.symm
  rw [upper,upper,← Set.Ioc_union_Ioi_eq_Ioi hab.le,
    measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
  exact lt_add_of_pos_left _ hp

theorem exists_quantile {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ z, upper z = ε := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds (by linarith : 1 - ε < 1))).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (gt_mem_nhds (by linarith : 0 < 1 - ε))).exists
  exact intermediate_value_univ a b upper_continuous
    ⟨by rw [upper_eq]; linarith,by rw [upper_eq]; linarith⟩

/-- Risk convention for the normal quantile. -/
def quantile (ε : ℝ) :=
  if h : 0 < ε ∧ ε < 1 then (exists_quantile h.1 h.2).choose else 0

theorem quantile_spec {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : upper (quantile ε) = ε := by
  rw [quantile,dite_eq_left (And.intro he he')]
  exact (exists_quantile he he').choose_spec

variable {A : Type*} [Fintype A] {w : A → ℝ}

theorem upper_limit (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (x : A → ℝ)
    (h₀ : ∑ a, w a * x a = 0) (h₁ : ∑ a, w a * x a ^ 2 = 1) (t : ℝ) :
    Tendsto (fun n => ∑ s : Fin n → A with t < statistic x s, DiscreteEntropy.iid w s)
      atTop (𝓝 (upper t)) := by
  have hh := limit hw ht x h₀ h₁
  have hb : (normal : Measure ℝ) (frontier (Set.Ioi t)) = 0 := by
    rw [frontier_Ioi]
    exact (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton t
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hh hb
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu).congr' ?_
  exact Eventually.of_forall fun _ => tail (word_nonneg hw) _ t

variable {ι : Type*} {f : Filter ι} {T : ι → ℝ} {z : ℝ}

/-- A moving cutoff can be squeezed by two fixed cutoffs. -/
theorem moving {G : ι → ℝ → ℝ} (hm : ∀ i, Antitone (G i))
    (h : ∀ x : ℝ, Tendsto (fun i => G i x) f (𝓝 (upper x))) (hz : Tendsto T f (𝓝 z)) :
    Tendsto (fun i => G i (T i)) f (𝓝 (upper z)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hh := upper_continuous.continuousAt (x := z)
    obtain ⟨y,hy,hy'⟩ := ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi z) hh).eventually (lt_mem_nhds ha) |>.and self_mem_nhdsWithin).exists
    filter_upwards [(h y).eventually (lt_mem_nhds hy),hz.eventually (gt_mem_nhds hy')]
      with i hi hj
    exact hi.trans_le (hm _ hj.le)
  intro a ha
  have hh := upper_continuous.continuousAt (x := z)
  obtain ⟨y,hy,hy'⟩ := ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Iio z) hh).eventually (gt_mem_nhds ha) |>.and self_mem_nhdsWithin).exists
  filter_upwards [(h y).eventually (gt_mem_nhds hy),hz.eventually (lt_mem_nhds hy')]
    with i hi hj
  exact (hm _ hj.le).trans_lt hi

end

end FiniteCLT
