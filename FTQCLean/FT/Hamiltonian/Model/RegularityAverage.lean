/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Stepwise
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Averages of an integrable function over short intervals inside the time steps

The Hamiltonian terms of Definition 15.2 may vary in time with no regularity. An integrable term
`f` on `[0, D]` is approximated in `L¹` by its averages over the intervals `[t, t + 1 / (n + 1)]`
cut to the time step of `t` (`NonMarkovianModel.stepAverage`). The averages are continuous on
each time step, and every closed linear condition on the values of `f` during a time step is
inherited: self-adjointness, a bound on the norm, membership in a closed subalgebra (locality),
vanishing. So a model with integrable terms is a limit of models with terms continuous on each
time step, to which the limit `Δ → 0` of Lemma 15.6 applies.

## Main definitions

* `NonMarkovianModel.stepAverage`: the averages over short intervals inside the time steps.
* `NonMarkovianModel.windowAverage`: the averages over the intervals `[t, t + 1 / (n + 1)]` on the
  whole line.

## Main statements

* `NonMarkovianModel.exists_continuousOn_eqOn_stepAverage`,
  `NonMarkovianModel.isStepwiseContinuous_stepAverage`: continuity on each time step.
* `NonMarkovianModel.stepAverage_mem`, `NonMarkovianModel.stepAverage_mem_step`,
  `NonMarkovianModel.norm_stepAverage_le`, `NonMarkovianModel.isSelfAdjoint_stepAverage`: closed
  linear conditions are inherited.
* `NonMarkovianModel.tendsto_integral_norm_stepAverage_sub`: convergence in `L¹`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and the remark after eq. (15.43) (p. 310).
-/

open MeasureTheory Set Filter Topology

open scoped Interval

namespace NonMarkovianModel

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The average of `f` over a short interval inside the time step**: at a time `t` of the step
`j = ⌊t⌋ < D`, the average of `f` over `[t, t + 1 / (n + 1)]`, with `f` replaced by `0` after the
end `j + 1` of the step; `0` outside `[0, D)`. -/
noncomputable def stepAverage (f : ℝ → E) (D n : ℕ) (t : ℝ) : E :=
  if t ∈ Ico (0 : ℝ) D then
    ((n : ℝ) + 1) • ∫ u in t..t + 1 / ((n : ℝ) + 1),
      (Ico (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1)).indicator f u
  else 0

/-- Outside `[0, D)` the average is `0`. -/
theorem stepAverage_of_notMem (f : ℝ → E) {D : ℕ} (n : ℕ) {t : ℝ} (ht : t ∉ Ico (0 : ℝ) D) :
    stepAverage f D n t = 0 := by
  classical
  simp only [stepAverage, ht, ite_false]

/-- **The average over a short window**: the average of `G` over `[t, t + 1 / (n + 1)]`. -/
noncomputable def windowAverage (G : ℝ → E) (n : ℕ) (t : ℝ) : E :=
  ((n : ℝ) + 1) • ∫ u in t..t + 1 / ((n : ℝ) + 1), G u

/-- During the step `j < D` the average is the window average of `f` cut off outside the step. -/
theorem stepAverage_eq_windowAverage (f : ℝ → E) {D : ℕ} (n : ℕ) {j : ℕ} (hj : j < D) {t : ℝ}
    (ht : t ∈ Ico (j : ℝ) (j + 1)) :
    stepAverage f D n t = windowAverage ((Ico (j : ℝ) (j + 1)).indicator f) n t := by
  have hD : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  rw [stepAverage, ite_eq_left ⟨(Nat.cast_nonneg j).trans ht.1, ht.2.trans_le hD⟩,
    Nat.floor_eq_on_Ico j t ht, windowAverage]

omit [NormedSpace ℝ E] in
/-- The function `f`, cut off outside the step `j < D`, is integrable on the line. -/
theorem integrable_indicator_Ico {f : ℝ → E} {D : ℕ} (hf : IntegrableOn f (Icc 0 (D : ℝ)))
    {j : ℕ} (hj : j < D) : Integrable ((Ico (j : ℝ) (j + 1)).indicator f) := by
  have hD : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  rw [integrable_indicator_iff measurableSet_Ico]
  exact hf.mono_set fun t ht => ⟨(Nat.cast_nonneg j).trans ht.1, ht.2.le.trans hD⟩

/-- **The window averages do not increase the `L¹` norm**, by Tonelli's theorem. -/
theorem lintegral_eNorm_windowAverage_le {G : ℝ → E} (hG : AEStronglyMeasurable G) (n : ℕ) :
    ∫⁻ t, ‖windowAverage G n t‖ₑ ≤ ∫⁻ t, ‖G t‖ₑ := by
  set h : ℝ := 1 / ((n : ℝ) + 1) with hh_def
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh : 0 < h := by positivity
  set S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioc p.1 (p.1 + h)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const h))
  have hpt : ∀ t, ‖windowAverage G n t‖ₑ ≤
      ENNReal.ofReal ((n : ℝ) + 1) * ∫⁻ u, S.indicator (fun p => ‖G p.2‖ₑ) (t, u) := by
    intro t
    have hind : (fun u => S.indicator (fun p => ‖G p.2‖ₑ) (t, u)) =
        (Ioc t (t + h)).indicator (fun u => ‖G u‖ₑ) := rfl
    rw [hind, lintegral_indicator measurableSet_Ioc, windowAverage, eNorm_smul,
      Real.eNorm_eq_ofReal hn.le, intervalIntegral.integral_of_le (by linarith)]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun t u => S.indicator (fun p => ‖G p.2‖ₑ) (t, u)) ((hG.eNorm.comp_snd).indicator hS)
  have hin : ∀ u, ∫⁻ t, S.indicator (fun p => ‖G p.2‖ₑ) (t, u) = ‖G u‖ₑ * ENNReal.ofReal h := by
    intro u
    have hind : (fun t => S.indicator (fun p => ‖G p.2‖ₑ) (t, u)) =
        (Ico (u - h) u).indicator (fun _ => ‖G u‖ₑ) := by
      funext t
      by_cases ht : t ∈ Ico (u - h) u
      · rw [indicator_of_mem ht,
          indicator_of_mem (show (t, u) ∈ S from ⟨ht.2, by linarith [ht.1]⟩)]
      · rw [indicator_of_notMem ht, indicator_of_notMem
          (show (t, u) ∉ S from fun hS' => ht ⟨by linarith [hS'.2], hS'.1⟩)]
    rw [hind, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
  calc ∫⁻ t, ‖windowAverage G n t‖ₑ
      ≤ ∫⁻ t, ENNReal.ofReal ((n : ℝ) + 1) * ∫⁻ u, S.indicator (fun p => ‖G p.2‖ₑ) (t, u) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((n : ℝ) + 1) * ∫⁻ u, ‖G u‖ₑ * ENNReal.ofReal h := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
      simp_rw [hin]
    _ = ∫⁻ u, ‖G u‖ₑ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_left_comm,
        ← ENNReal.ofReal_mul hn.le, hh_def, mul_one_div_cancel hn.ne', ENNReal.ofReal_one,
        mul_one]

/-- The window averages of an integrable function are continuous. -/
theorem continuous_windowAverage {G : ℝ → E} (hG : Integrable G) (n : ℕ) :
    Continuous (windowAverage G n) := by
  have hc := intervalIntegral.continuous_primitive (fun _ _ => hG.intervalIntegrable) 0
  have heq : windowAverage G n = fun t => ((n : ℝ) + 1) •
      ((∫ u in (0 : ℝ)..t + 1 / ((n : ℝ) + 1), G u) - ∫ u in (0 : ℝ)..t, G u) := by
    funext t
    rw [windowAverage, intervalIntegral.integral_interval_sub_left hG.intervalIntegrable
      hG.intervalIntegrable]
  rw [heq]
  exact continuous_const.smul ((hc.comp (continuous_id.add continuous_const)).sub hc)

/-- The window averages of an integrable function are integrable. -/
theorem integrable_windowAverage {G : ℝ → E} (hG : Integrable G) (n : ℕ) :
    Integrable (windowAverage G n) :=
  ⟨(continuous_windowAverage hG n).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 <|
    (lintegral_eNorm_windowAverage_le hG.aestronglyMeasurable n).trans_lt
      (hasFiniteIntegral_iff_eNorm.1 hG.hasFiniteIntegral)⟩

/-- **The averages are continuous on each time step**: on `[j, j + 1)` they agree with a function
continuous on the closed step. -/
theorem exists_continuousOn_eqOn_stepAverage {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) {j : ℕ} (hj : j < D) :
    ∃ g : ℝ → E, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => stepAverage f D n (j + s)) g (Ico 0 1) := by
  refine ⟨fun s => windowAverage ((Ico (j : ℝ) (j + 1)).indicator f) n (j + s),
    ((continuous_windowAverage (integrable_indicator_Ico hf hj) n).comp
      (continuous_const.add continuous_id)).continuousOn, fun s hs => ?_⟩
  exact stepAverage_eq_windowAverage f n hj ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The averages are integrable on `[0, D]`. -/
theorem intervalIntegrable_stepAverage {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) :
    IntervalIntegrable (stepAverage f D n) volume 0 D := by
  have hstep : ∀ k < D,
      IntervalIntegrable (stepAverage f D n) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Nat.cast_succ, intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact (((continuous_windowAverage (integrable_indicator_Ico hf hk) n).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun
      (fun t ht => (stepAverage_eq_windowAverage f n hk (Ioo_subset_Ico_self ht)).symm)
      measurableSet_Ioo
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ)) hstep

variable [CompleteSpace E]

/-- The integral over an interval of a function with values in a closed subspace lies in the
subspace. -/
theorem intervalIntegral_mem {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) {φ : ℝ → E}
    (hφ : ∀ u, φ u ∈ K) (a b : ℝ) : ∫ u in a..b, φ u ∈ K := by
  by_cases hi : IntervalIntegrable φ volume a b
  · rcases eq_or_ne a b with rfl | hab
    · rw [intervalIntegral.integral_same]
      exact K.zero_mem
    · have hvol : volume (Ι a b) ≠ 0 := by
        rw [Real.volume_uIoc]
        simp [sub_eq_zero, hab.symm]
      have hm := K.convex.set_average_mem hK hvol
        (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) (Eventually.of_forall hφ) hi.def'
      rw [interval_average_eq] at hm
      have := K.smul_mem (b - a) hm
      rwa [smul_inv_smul₀ (sub_ne_zero.2 hab.symm)] at this
  · rw [intervalIntegral.integral_undef hi]
    exact K.zero_mem

/-- The deviation of a window average from the value at the start of the window is the window
average of the deviation. -/
theorem windowAverage_sub {G : ℝ → E} (n : ℕ) {t : ℝ}
    (hG : IntervalIntegrable G volume t (t + 1 / ((n : ℝ) + 1))) :
    windowAverage G n t - G t =
      ((n : ℝ) + 1) • ∫ u in t..t + 1 / ((n : ℝ) + 1), (G u - G t) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [windowAverage, intervalIntegral.integral_sub hG intervalIntegrable_const,
    intervalIntegral.integral_const, smul_sub, add_sub_cancel_left, smul_smul,
    mul_one_div_cancel hn, one_smul]

/-- **The window averages of a continuous function with compact support converge in `L¹`**, by
uniform continuity. -/
theorem tendsto_lintegral_windowAverage_sub_of_continuous {g : ℝ → E} (hc : Continuous g)
    (hs : HasCompactSupport g) :
    Tendsto (fun n : ℕ => ∫⁻ t, ‖windowAverage g n t - g t‖ₑ) atTop (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ := hs.exists_pos_le_norm
  have hzero : ∀ x : ℝ, R < x ∨ x < -R → g x = 0 := fun x hx =>
    hR x (by rw [Real.norm_eq_abs, le_abs]; rcases hx with hx | hx <;> [left; right] <;> linarith)
  have hu := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  rw [ENNReal.ofReal_pos] at hr0
  have hL : 0 < 2 * R + 1 := by linarith
  set δ : ℝ := r / (2 * R + 1) with hδ_def
  obtain ⟨η, hη, hgη⟩ := hu δ (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn0]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hhN : 1 / ((n : ℝ) + 1) < η :=
    lt_of_le_of_lt (by gcongr) hN
  have hpt : ∀ t, ‖windowAverage g n t - g t‖ₑ ≤
      (Icc (-R - 1) R).indicator (fun _ => ENNReal.ofReal δ) t := by
    intro t
    rw [windowAverage_sub n (hc.intervalIntegrable _ _)]
    have hwin : ∀ u ∈ Ι t (t + 1 / ((n : ℝ) + 1)), t < u ∧ u ≤ t + 1 / ((n : ℝ) + 1) := by
      intro u hu'
      rwa [uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hu'
    have hbound : ∀ C, (∀ u ∈ Ι t (t + 1 / ((n : ℝ) + 1)), ‖g u - g t‖ ≤ C) →
        ‖((n : ℝ) + 1) • ∫ u in t..t + 1 / ((n : ℝ) + 1), (g u - g t)‖ ≤ C := by
      intro C hC
      rw [norm_smul, Real.norm_of_nonneg hn0.le]
      calc ((n : ℝ) + 1) * ‖∫ u in t..t + 1 / ((n : ℝ) + 1), (g u - g t)‖
          ≤ ((n : ℝ) + 1) * (C * |t + 1 / ((n : ℝ) + 1) - t|) := by
            gcongr
            exact intervalIntegral.norm_integral_le_of_norm_le_const hC
        _ = C := by
            rw [add_sub_cancel_left, abs_of_pos (by positivity)]
            field_simp
    by_cases ht : t ∈ Icc (-R - 1) R
    · rw [indicator_of_mem ht, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (hbound δ fun u hu' => ?_)
      rw [← dist_eq_norm]
      refine (hgη ?_).le
      obtain ⟨h1, h2⟩ := hwin u hu'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · rw [indicator_of_notMem ht, nonpos_iff_eq_zero, eNorm_eq_zero, ← norm_le_zero_iff]
      refine hbound 0 fun u hu' => ?_
      obtain ⟨h1, h2⟩ := hwin u hu'
      simp only [mem_Icc, not_and_or, not_le] at ht
      rw [hzero t (by rcases ht with ht | ht <;> [right; left] <;> linarith),
        hzero u (by rcases ht with ht | ht <;> [right; left] <;> linarith), sub_zero,
        norm_zero]
  calc ∫⁻ t, ‖windowAverage g n t - g t‖ₑ
      ≤ ∫⁻ t, (Icc (-R - 1) R).indicator (fun _ => ENNReal.ofReal δ) t := lintegral_mono hpt
    _ = ENNReal.ofReal δ * ENNReal.ofReal (R - (-R - 1)) := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul (by positivity), hδ_def]
      congr 1
      field_simp
      ring
    _ ≤ ε := hr.le

/-- **The window averages of an integrable function converge in `L¹`**, by density of the
continuous functions with compact support. -/
theorem tendsto_lintegral_windowAverage_sub {G : ℝ → E} (hG : Integrable G) :
    Tendsto (fun n : ℕ => ∫⁻ t, ‖windowAverage G n t - G t‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by simp [hε.ne']
  obtain ⟨g, hgs, hgG, hgc, hgi⟩ := hG.exists_hasCompactSupport_lintegral_sub_le hε3
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_lintegral_windowAverage_sub_of_continuous hgc hgs) (ε / 3)
    (pos_iff_ne_zero.2 hε3)] with n hn
  have hsplit : ∀ t, windowAverage G n t - G t =
      windowAverage (G - g) n t + (windowAverage g n t - g t) + (g t - G t) := by
    intro t
    have hlin : windowAverage (G - g) n t = windowAverage G n t - windowAverage g n t := by
      rw [windowAverage, windowAverage, windowAverage, ← smul_sub,
        ← intervalIntegral.integral_sub hG.intervalIntegrable hgi.intervalIntegrable]
      rfl
    rw [hlin]
    abel
  have hm₁ : AEMeasurable (fun t => ‖windowAverage (G - g) n t‖ₑ) volume :=
    (continuous_windowAverage (hG.sub hgi) n).aestronglyMeasurable.eNorm
  have hm₃ : AEMeasurable (fun t => ‖G t - g t‖ₑ) volume :=
    (hG.sub hgi).aestronglyMeasurable.eNorm
  calc ∫⁻ t, ‖windowAverage G n t - G t‖ₑ
      ≤ ∫⁻ t, (‖windowAverage (G - g) n t‖ₑ + ‖windowAverage g n t - g t‖ₑ +
          ‖G t - g t‖ₑ) := by
        refine lintegral_mono fun t => ?_
        rw [hsplit, eNorm_sub_rev (G t) (g t)]
        exact (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ = (∫⁻ t, ‖windowAverage (G - g) n t‖ₑ) + (∫⁻ t, ‖windowAverage g n t - g t‖ₑ) +
          ∫⁻ t, ‖G t - g t‖ₑ := by
        rw [lintegral_add_right' _ hm₃, lintegral_add_left' hm₁]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        exact (lintegral_eNorm_windowAverage_le (hG.sub hgi).aestronglyMeasurable n).trans hgG
    _ = ε := ENNReal.add_thirds ε

/-- The window averages of an integrable function converge in `L¹`, Bochner form. -/
theorem tendsto_integral_norm_windowAverage_sub {G : ℝ → E} (hG : Integrable G) :
    Tendsto (fun n : ℕ => ∫ t, ‖windowAverage G n t - G t‖) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_windowAverage_sub hG)
  rw [ENNReal.toReal_zero] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, integral_norm_eq_lintegral_eNorm
    (f := fun t => windowAverage G n t - G t)
    ((integrable_windowAverage hG n).sub hG).aestronglyMeasurable]

/-- **A closed linear condition during a time step is inherited by the averages**: if `f` takes
its values in the closed subspace `K` during the step `j`, so do its averages. -/
theorem stepAverage_mem_step {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) {f : ℝ → E}
    {D : ℕ} (n : ℕ) {j : ℕ} (hf : ∀ s ∈ Ico (0 : ℝ) 1, f (j + s) ∈ K) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : stepAverage f D n (j + s) ∈ K := by
  have hfl : ⌊(j : ℝ) + s⌋₊ = j :=
    Nat.floor_eq_on_Ico j _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [stepAverage]
  split_ifs
  · rw [hfl]
    refine K.smul_mem _ (intervalIntegral_mem hK (fun u => ?_) _ _)
    by_cases hu : u ∈ Ico (j : ℝ) (j + 1)
    · rw [indicator_of_mem hu]
      simpa using hf (u - j) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [indicator_of_notMem hu]
      exact K.zero_mem
  · exact K.zero_mem

/-- If `f` takes its values in the closed subspace `K` on `[0, D)`, so do its averages, at all
times. -/
theorem stepAverage_mem {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) {f : ℝ → E} {D : ℕ}
    (n : ℕ) (hf : ∀ s ∈ Ico (0 : ℝ) D, f s ∈ K) (t : ℝ) : stepAverage f D n t ∈ K := by
  by_cases ht : t ∈ Ico (0 : ℝ) D
  · have hjt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht.1
    have htj : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
    have hjD : (⌊t⌋₊ : ℝ) + 1 ≤ D := by exact_mod_cast (Nat.floor_lt ht.1).2 ht.2
    have hmem := stepAverage_mem_step hK (D := D) n (j := ⌊t⌋₊) (s := t - ⌊t⌋₊)
      (fun s hs => hf _ ⟨by linarith [hs.1, (Nat.cast_nonneg ⌊t⌋₊ : (0 : ℝ) ≤ ⌊t⌋₊)],
        by linarith [hs.2]⟩) ⟨by linarith, by linarith⟩
    rwa [add_sub_cancel] at hmem
  · rw [stepAverage_of_notMem f n ht]
    exact K.zero_mem

omit [CompleteSpace E] in
/-- **A bound on the norm is inherited by the averages.** -/
theorem norm_stepAverage_le {f : ℝ → E} {D : ℕ} (n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ s ∈ Ico (0 : ℝ) D, ‖f s‖ ≤ η) (t : ℝ) : ‖stepAverage f D n t‖ ≤ η := by
  rw [stepAverage]
  split_ifs with ht
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hjD : (⌊t⌋₊ : ℝ) + 1 ≤ D := by exact_mod_cast (Nat.floor_lt ht.1).2 ht.2
    have hb : ∀ u ∈ Ι t (t + 1 / ((n : ℝ) + 1)),
        ‖(Ico (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1)).indicator f u‖ ≤ η := by
      intro u _
      by_cases hu : u ∈ Ico (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1)
      · rw [indicator_of_mem hu]
        exact hf u ⟨(Nat.cast_nonneg _).trans hu.1, hu.2.trans_le hjD⟩
      · rw [indicator_of_notMem hu, norm_zero]
        exact hη
    rw [norm_smul, Real.norm_of_nonneg hn.le]
    calc ((n : ℝ) + 1) * ‖∫ u in t..t + 1 / ((n : ℝ) + 1),
          (Ico (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1)).indicator f u‖
        ≤ ((n : ℝ) + 1) * (η * |t + 1 / ((n : ℝ) + 1) - t|) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = η := by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]
          field_simp
  · simpa using hη

omit [CompleteSpace E] in
/-- **A bound on the norm during a time step is inherited by the averages.** -/
theorem norm_stepAverage_le_step {f : ℝ → E} {D : ℕ} (n : ℕ) {j : ℕ} {η : ℝ}
    (hf : ∀ s ∈ Ico (0 : ℝ) 1, ‖f (j + s)‖ ≤ η) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖stepAverage f D n (j + s)‖ ≤ η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hf 0 ⟨le_rfl, one_pos⟩)
  have hfl : ⌊(j : ℝ) + s⌋₊ = j :=
    Nat.floor_eq_on_Ico j _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : stepAverage f D n (j + s) =
      stepAverage ((Ico (j : ℝ) (j + 1)).indicator f) D n (j + s) := by
    simp only [stepAverage, hfl, indicator_indicator, inter_self]
  rw [h1]
  refine norm_stepAverage_le n hη (fun u _ => ?_) _
  by_cases hu : u ∈ Ico (j : ℝ) (j + 1)
  · rw [indicator_of_mem hu]
    simpa using hf (u - j) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [indicator_of_notMem hu, norm_zero]
    exact hη

/-- **The averages converge to `f` in `L¹`**: `∫₀ᴰ ‖f_n - f‖ → 0`. -/
theorem tendsto_integral_norm_stepAverage_sub {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) :
    Filter.Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..D, ‖stepAverage f D n t - f t‖) Filter.atTop
      (nhds 0) := by
  have hfi : IntervalIntegrable f volume 0 D :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg D)).2 hf
  have hbound : ∀ n : ℕ, ∫ t in (0 : ℝ)..D, ‖stepAverage f D n t - f t‖ ≤
      ∑ j ∈ Finset.range D, ∫ t, ‖windowAverage ((Ico (j : ℝ) (j + 1)).indicator f) n t -
        (Ico (j : ℝ) (j + 1)).indicator f t‖ := by
    intro n
    have hint : ∀ k < D, IntervalIntegrable (fun t => ‖stepAverage f D n t - f t‖) volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hk
      refine ((intervalIntegrable_stepAverage hf n).sub hfi).norm.mono_set
        (uIcc_subset_uIcc (mem_uIcc_of_le (Nat.cast_nonneg k) ?_)
          (mem_uIcc_of_le (Nat.cast_nonneg _) hk'))
      exact (Nat.cast_le.2 (Nat.le_succ k)).trans hk'
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ)) hint
    simp only [Nat.cast_zero, Nat.cast_succ] at hsum
    rw [← hsum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj : j < D := Finset.mem_range.1 hj
    have hF := integrable_indicator_Ico hf hj
    calc ∫ t in (j : ℝ)..(j : ℝ) + 1, ‖stepAverage f D n t - f t‖
        = ∫ t in Ioo (j : ℝ) (j + 1), ‖windowAverage ((Ico (j : ℝ) (j + 1)).indicator f) n t -
            (Ico (j : ℝ) (j + 1)).indicator f t‖ := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have ht' : t ∈ Ico (j : ℝ) (j + 1) := Ioo_subset_Ico_self ht
          simp only [stepAverage_eq_windowAverage f n hj ht', indicator_of_mem ht']
      _ ≤ _ := setIntegral_le_integral ((integrable_windowAverage hF n).sub hF).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (Nat.cast_nonneg D)
    fun _ _ => norm_nonneg _) hbound ?_
  simpa using tendsto_finsetSum (Finset.range D) fun j hj =>
    tendsto_integral_norm_windowAverage_sub (integrable_indicator_Ico hf (Finset.mem_range.1 hj))

end Average

section CStar

open NonMarkovianLimit

variable {A : Type*} [CStarAlgebra A]

/-- **The averages of an integrable function are continuous on each time step.** -/
theorem isStepwiseContinuous_stepAverage {f : ℝ → A} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) :
    IsStepwiseContinuous (stepAverage f D n) D :=
  fun _ hj => exists_continuousOn_eqOn_stepAverage hf n hj

/-- **The averages of a self-adjoint function are self-adjoint.** -/
theorem isSelfAdjoint_stepAverage {f : ℝ → A} {D : ℕ} (n : ℕ)
    (hf : ∀ s ∈ Ico (0 : ℝ) D, IsSelfAdjoint (f s)) (t : ℝ) :
    IsSelfAdjoint (stepAverage f D n t) :=
  stepAverage_mem (K := selfAdjoint.submodule ℝ A) (isClosed_eq continuous_star continuous_id)
    n hf t

end CStar

end NonMarkovianModel
