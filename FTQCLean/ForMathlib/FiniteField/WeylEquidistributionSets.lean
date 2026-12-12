/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WeylEquidistribution
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weyl equidistribution: sets with null boundary and intervals

From `WeylEquidistribution.tendsto_avg` the empirical measures of the orbit `n α` converge
weakly to Haar measure on `ℝ/ℤ`; the portmanteau theorem then gives convergence of the
proportion of `n < N` with `n α ∈ E` for every set `E` with Haar-null frontier.
For arcs this is the classical statement about fractional parts:
`#{n < N : {n α} ∈ (a, b)} / N → b - a`.

## Main results

* `WeylEquidistribution.tendsto_emp`: empirical measures → Haar measure, weakly.
* `WeylEquidistribution.tendsto_card_div`: sets with null frontier.
* `WeylEquidistribution.tendsto_card_fract_div`: the interval form.
-/

open MeasureTheory Filter Topology Finset AddCircle

namespace WeylEquidistribution

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The empirical measure of the orbit `0, α, …, N α`. -/
noncomputable def emp (α : 𝕋) (N : ℕ) : ProbabilityMeasure 𝕋 :=
  ⟨empiricalMeasure (· + α) 0 N, inferInstance⟩

/-- Normalized Haar measure as a probability measure. -/
noncomputable def haarP : ProbabilityMeasure 𝕋 := ⟨haarAddCircle, inferInstance⟩

lemma iterate_eq (α : 𝕋) (k : ℕ) : (· + α)^[k] 0 = k • α := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, succ_nsmul]

lemma integral_emp (α : 𝕋) (g : C(𝕋, ℂ)) (N : ℕ) :
    ∫ y, g y ∂(emp α N : Measure 𝕋) = avg α g (N + 1) := by
  rw [emp, ProbabilityMeasure.coe_mk, integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage, birkhoffSum, avg]
  simp_rw [iterate_eq]
  rw [NNReal.smul_def, Complex.real_smul, NNReal.coe_inv, div_eq_inv_mul]
  push_cast
  rfl

theorem tendsto_emp {α : ℝ} (hα : Irrational α) :
    Tendsto (emp (α : 𝕋)) atTop (𝓝 haarP) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have h := (tendsto_avg hα f.toContinuousMap).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  exact (integral_emp _ f.toContinuousMap N).symm

open Classical in
lemma emp_apply (α : 𝕋) (N : ℕ) (E : Set 𝕋) :
    (emp α N : Measure 𝕋) E = ((N + 1 : ℕ) : ENNReal)⁻¹ * #{n ∈ range (N + 1) | n • α ∈ E} := by
  rw [emp, ProbabilityMeasure.coe_mk, empiricalMeasure, birkhoffAverage, birkhoffSum,
    Measure.smul_apply, Measure.finsetSum_apply]
  simp_rw [iterate_eq, Measure.dirac_apply]
  rw [Finset.card_filter, ENNReal.smul_def]
  push_cast
  simp only [Set.indicator, Pi.one_apply, smul_eq_mul]
  rw [ENNReal.coe_inv (by positivity)]
  push_cast
  rfl

open Classical in
/-- **Equidistribution for sets with null boundary**: for irrational `α` and a set `E`
whose frontier is Haar-null, the proportion of `n < N` with `n α ∈ E` tends to `|E|`. -/
theorem tendsto_card_div {α : ℝ} (hα : Irrational α) {E : Set 𝕋}
    (hE : haarAddCircle (frontier E) = 0) :
    Tendsto (fun N : ℕ => (#{n ∈ range N | n • (α : 𝕋) ∈ E} : ℝ) / N) atTop
      (𝓝 (haarAddCircle E).toReal) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (tendsto_emp hα)
    (E := E) hE
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h2.congr fun N => ?_
  rw [Function.comp_apply, emp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

lemma haar_eq : (haarAddCircle : Measure 𝕋) = volume := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

lemma volume_singleton (x : 𝕋) : volume ({x} : Set 𝕋) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  calc volume ({x} : Set 𝕋) ≤ volume (Metric.closedBall x (ε / 2)) :=
        measure_mono (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min 1 (2 * (ε / 2))) := volume_closedBall 1 _
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- The arc `(a, b)` of `ℝ/ℤ`. -/
def arc (a b : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Set.Ioo a b

lemma mem_arc_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (x : ℝ) :
    (x : 𝕋) ∈ arc a b ↔ Int.fract x ∈ Set.Ioo a b := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← coe_fract x] at hyx
    have h0 : (0 : ℝ) + 1 = 1 := zero_add 1
    have hy' : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hf : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨Int.fract_nonneg x, by rw [h0]; exact Int.fract_lt_one x⟩
    rw [← (coe_eq_coe_iff_of_mem_Ico hy' hf).1 hyx]
    exact hy
  · intro h
    exact ⟨Int.fract x, h, coe_fract x⟩

lemma preimage_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((↑) : ℝ → 𝕋) ⁻¹' arc a b ∩ Set.Ioc 0 (0 + 1) = Set.Ioo a b := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add]
  constructor
  · rintro ⟨hx, hx0, hx1⟩
    rw [mem_arc_iff ha hb] at hx
    rcases hx1.lt_or_eq with hx1 | rfl
    · rwa [Int.fract_eq_self.2 ⟨hx0.le, hx1⟩] at hx
    · rw [Int.fract_one] at hx
      exact absurd hx.1 (not_lt.2 ha)
  · intro hx
    refine ⟨⟨x, hx, rfl⟩, by linarith [hx.1], by linarith [hx.2]⟩

lemma isOpen_arc (a b : ℝ) : IsOpen (arc a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma volume_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (arc a b) = ENNReal.ofReal (b - a) := by
  rw [add_projection_respects_measure 1 0 (isOpen_arc a b).measurableSet, preimage_arc ha hb,
    Real.volume_Ioo]

lemma frontier_arc (a b : ℝ) : frontier (arc a b) ⊆ {(a : 𝕋), (b : 𝕋)} := by
  have hK : IsCompact (((↑) : ℝ → 𝕋) '' Set.Icc a b) :=
    isCompact_Icc.image continuous_quotient_mk'
  have hc : closure (arc a b) ⊆ ((↑) : ℝ → 𝕋) '' Set.Icc a b :=
    closure_minimal (Set.image_mono Set.Ioo_subset_Icc_self) hK.isClosed
  intro x hx
  rw [frontier, (isOpen_arc a b).interior_eq] at hx
  obtain ⟨y, hy, rfl⟩ := hc hx.1
  rcases hy.1.lt_or_eq with h1 | rfl
  · rcases hy.2.lt_or_eq with h2 | rfl
    · exact absurd ⟨y, ⟨h1, h2⟩, rfl⟩ hx.2
    · exact Or.inr rfl
  · exact Or.inl rfl

lemma haar_frontier_arc (a b : ℝ) : haarAddCircle (frontier (arc a b)) = 0 := by
  rw [haar_eq]
  refine measure_mono_null (frontier_arc a b) ?_
  rw [Set.insert_eq]
  exact measure_union_null (volume_singleton _) (volume_singleton _)

/-- **Weyl's theorem, interval form**: for irrational `α` and `0 ≤ a ≤ b ≤ 1`, the proportion
of `n < N` whose fractional part `{n α}` lies in `(a, b)` tends to `b - a`. -/
theorem tendsto_card_fract_div {α : ℝ} (hα : Irrational α) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (#{n ∈ range N | Int.fract (((n : ℕ) : ℝ) * α) ∈ Set.Ioo a b} : ℝ) / N) atTop
      (𝓝 (b - a)) := by
  classical
  have h := tendsto_card_div hα (haar_frontier_arc a b)
  rw [haar_eq, volume_arc ha hb, ENNReal.toReal_ofReal (by linarith)] at h
  have e : ∀ n : ℕ, n • (α : 𝕋) ∈ arc a b ↔ Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b :=
    fun n => by
    rw [← mem_arc_iff ha hb, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  refine h.congr fun N => ?_
  rw [Finset.filter_congr fun n _ => e n]

end WeylEquidistribution
