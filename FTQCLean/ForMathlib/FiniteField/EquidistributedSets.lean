/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WeylCriterion
import FTQCLean.ForMathlib.FiniteField.WeylEquidistributionSets

/-!
# Equidistributed sequences: counting in sets and intervals

For any equidistributed sequence `x : ℕ → ℝ/ℤ` the empirical measures
`(1/(N+1)) ∑_{n ≤ N} δ_{x n}` converge weakly to Haar measure, so by the portmanteau theorem
the proportion of `n < N` with `x n ∈ E` tends to `|E|` whenever `∂E` is Haar-null.
For a real sequence `y` equidistributed mod 1 this gives
`#{n < N : {y n} ∈ [a, b)} / N → b - a`.

## Main results

* `WeylCriterion.Equidistributed.tendsto_card_div`: sets with null frontier.
* `WeylCriterion.Equidistributed.tendsto_card_fract_div`: half-open intervals of fractional
  parts.
-/

open MeasureTheory Filter Topology Finset AddCircle

namespace WeylCriterion

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The empirical measure of `x 0, …, x N`. -/
noncomputable def emp (x : ℕ → 𝕋) (N : ℕ) : Measure 𝕋 :=
  ((N + 1 : ℕ) : ENNReal)⁻¹ • ∑ n ∈ range (N + 1), Measure.dirac (x n)

open Classical in
lemma emp_apply (x : ℕ → 𝕋) (N : ℕ) (E : Set 𝕋) :
    emp x N E = ((N + 1 : ℕ) : ENNReal)⁻¹ * #{n ∈ range (N + 1) | x n ∈ E} := by
  rw [emp, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp_rw [Measure.dirac_apply]
  rw [Finset.card_filter]
  push_cast
  simp only [Set.indicator, Pi.one_apply]

instance (x : ℕ → 𝕋) (N : ℕ) : IsProbabilityMeasure (emp x N) := by
  constructor
  classical
  rw [emp_apply]
  simp only [Set.mem_univ, filter_true, card_range]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

lemma integral_emp (x : ℕ → 𝕋) (g : C(𝕋, ℂ)) (N : ℕ) :
    ∫ y, g y ∂(emp x N) = avg x g (N + 1) := by
  rw [emp, integral_smul_measure, integral_finsetSum_measure fun n _ =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_dirac]
  rw [avg, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, div_eq_inv_mul]
  push_cast
  rfl

/-- The empirical measure as a probability measure. -/
noncomputable def empP (x : ℕ → 𝕋) (N : ℕ) : ProbabilityMeasure 𝕋 := ⟨emp x N, inferInstance⟩

lemma tendsto_emp {x : ℕ → 𝕋} (hx : Equidistributed x) :
    Tendsto (empP x) atTop
      (𝓝 WeylEquidistribution.haarP) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have h := (hx f.toContinuousMap).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  exact (integral_emp x f.toContinuousMap N).symm

open Classical in
/-- For an equidistributed sequence and a set `E` with Haar-null frontier, the proportion of
`n < N` with `x n ∈ E` tends to `|E|`. -/
theorem Equidistributed.tendsto_card_div {x : ℕ → 𝕋} (hx : Equidistributed x) {E : Set 𝕋}
    (hE : haarAddCircle (frontier E) = 0) :
    Tendsto (fun N : ℕ => (#{n ∈ range N | x n ∈ E} : ℝ) / N) atTop
      (𝓝 (haarAddCircle E).toReal) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (tendsto_emp hx)
    (E := E) hE
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h2.congr fun N => ?_
  rw [Function.comp_apply, empP, ProbabilityMeasure.coe_mk, emp_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The half-open arc `[a, b)` of `ℝ/ℤ`. -/
def arcIco (a b : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Set.Ico a b

lemma mem_arcIco_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (x : ℝ) :
    (x : 𝕋) ∈ arcIco a b ↔ Int.fract x ∈ Set.Ico a b := by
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

open WeylEquidistribution in
lemma frontier_arcIco (a b : ℝ) : frontier (arcIco a b) ⊆ {(a : 𝕋), (b : 𝕋)} := by
  have hK : IsCompact (((↑) : ℝ → 𝕋) '' Set.Icc a b) :=
    isCompact_Icc.image continuous_quotient_mk'
  have hc : closure (arcIco a b) ⊆ ((↑) : ℝ → 𝕋) '' Set.Icc a b :=
    closure_minimal (Set.image_mono Set.Ico_subset_Icc_self) hK.isClosed
  have hi : arc a b ⊆ interior (arcIco a b) :=
    interior_maximal (Set.image_mono Set.Ioo_subset_Ico_self) (isOpen_arc a b)
  intro x hx
  rw [frontier] at hx
  obtain ⟨y, hy, rfl⟩ := hc hx.1
  rcases hy.1.lt_or_eq with h1 | rfl
  · rcases hy.2.lt_or_eq with h2 | rfl
    · exact absurd (hi ⟨y, ⟨h1, h2⟩, rfl⟩) hx.2
    · exact Or.inr rfl
  · exact Or.inl rfl

open WeylEquidistribution in
lemma haar_arcIco {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    haarAddCircle (arcIco a b) = ENNReal.ofReal (b - a) := by
  rw [haar_eq, ← volume_arc ha hb]
  refine le_antisymm ?_ (measure_mono (Set.image_mono Set.Ioo_subset_Ico_self))
  calc volume (arcIco a b) ≤ volume (arc a b ∪ {(a : 𝕋)}) := by
        refine measure_mono ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases hy.1.lt_or_eq with h1 | rfl
        · exact Or.inl ⟨y, ⟨h1, hy.2⟩, rfl⟩
        · exact Or.inr rfl
    _ ≤ volume (arc a b) + volume ({(a : 𝕋)} : Set 𝕋) := measure_union_le _ _
    _ = volume (arc a b) := by rw [volume_singleton, add_zero]

open WeylEquidistribution in
lemma haar_frontier_arcIco (a b : ℝ) : haarAddCircle (frontier (arcIco a b)) = 0 := by
  rw [haar_eq]
  refine measure_mono_null (frontier_arcIco a b) ?_
  rw [Set.insert_eq]
  exact measure_union_null (volume_singleton _) (volume_singleton _)

/-- For an equidistributed real sequence `y` (mod 1) and `0 ≤ a ≤ b ≤ 1`, the proportion of
`n < N` with `{y n} ∈ [a, b)` tends to `b - a`. -/
theorem Equidistributed.tendsto_card_fract_div {y : ℕ → ℝ}
    (hy : Equidistributed fun n => (y n : 𝕋)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (#{n ∈ range N | Int.fract (y n) ∈ Set.Ico a b} : ℝ) / N) atTop
      (𝓝 (b - a)) := by
  classical
  have h := hy.tendsto_card_div (haar_frontier_arcIco a b)
  rw [haar_arcIco ha hb, ENNReal.toReal_ofReal (by linarith)] at h
  refine h.congr fun N => ?_
  rw [Finset.filter_congr fun n _ => mem_arcIco_iff ha hb (y n)]

end WeylCriterion
