/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Weyl's equidistribution theorem

For irrational `α`, the sequence `n α` (mod 1) is equidistributed on `ℝ/ℤ`: for every
continuous `f : AddCircle 1 → ℂ`,
`(1/N) ∑_{n < N} f(n α) → ∫ f ∂(Haar)`.

The proof is Weyl's: for a nontrivial character `e_k` the averages are a geometric
sum bounded by `2 / (N |e_k(α) - 1|)`, and `e_k(α) ≠ 1` because `α` is irrational; the
claim extends linearly to trigonometric polynomials and then, by an `ε/3` argument, to
their uniform closure, which is all of `C(ℝ/ℤ, ℂ)` (`span_fourier_closure_eq_top`).

## Main results

* `WeylEquidistribution.tendsto_avg_fourier`: Weyl sums of nontrivial characters → 0.
* `WeylEquidistribution.tendsto_avg`: Weyl's equidistribution theorem.
-/

open MeasureTheory Filter Topology Finset AddCircle

namespace WeylEquidistribution

local notation "𝕋" => AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma integrable (f : C(𝕋, ℂ)) : Integrable f (haarAddCircle (T := 1)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Weyl average `(1/N) ∑_{n < N} f(n α)`. -/
noncomputable def avg (α : 𝕋) (f : C(𝕋, ℂ)) (N : ℕ) : ℂ := (∑ n ∈ range N, f (n • α)) / N

lemma integral_fourier (k : ℤ) :
    ∫ x, fourier (T := 1) k x ∂haarAddCircle = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff, neg_zero] at h
  simp only [fourier_zero, one_smul] at h
  rw [h, Pi.single_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

lemma fourier_nsmul (k : ℤ) (α : 𝕋) (n : ℕ) : fourier k (n • α) = fourier k α ^ n := by
  rw [fourier_apply, fourier_apply, smul_comm, toCircle_nsmul]
  push_cast
  rfl

lemma fourier_ne_one {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    fourier k (α : 𝕋) ≠ 1 := by
  intro h
  rw [fourier_apply] at h
  have h1 : toCircle (k • (α : 𝕋)) = toCircle (0 : 𝕋) := by
    rw [toCircle_zero]; exact Circle.ext (by simpa using h)
  have h2 := injective_toCircle one_ne_zero h1
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
  apply hα
  refine ⟨(m : ℚ) / k, ?_⟩
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp
  linarith

/-- Weyl averages of a nontrivial character tend to `0`. -/
lemma tendsto_avg_fourier {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (avg (α : 𝕋) (fourier k)) atTop (𝓝 0) := by
  set z := fourier k (α : 𝕋)
  have hz : z ≠ 1 := fourier_ne_one hα hk
  have hz1 : ‖z‖ = 1 := by
    simp only [z, fourier_apply]; exact Circle.norm_coe _
  have hsum : ∀ N, ∑ n ∈ range N, fourier k (n • (α : 𝕋)) = (z ^ N - 1) / (z - 1) := by
    intro N
    simp_rw [fourier_nsmul]
    exact geom_sum_eq hz N
  have hb : ∀ N : ℕ, ‖avg (α : 𝕋) (fourier k) N‖ ≤ 2 / ‖z - 1‖ / N := by
    intro N
    rw [avg, hsum, norm_div, norm_div, Complex.norm_natCast]
    gcongr
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  have hz0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  refine squeeze_zero_norm hb ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma avg_add (α : 𝕋) (f g : C(𝕋, ℂ)) (N : ℕ) :
    avg α (f + g) N = avg α f N + avg α g N := by
  simp only [avg, ContinuousMap.add_apply, sum_add_distrib, add_div]

lemma avg_smul (α : 𝕋) (c : ℂ) (f : C(𝕋, ℂ)) (N : ℕ) : avg α (c • f) N = c * avg α f N := by
  simp only [avg, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

lemma norm_avg_le (α : 𝕋) (f : C(𝕋, ℂ)) (N : ℕ) : ‖avg α f N‖ ≤ ‖f‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg]
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
  calc ‖∑ n ∈ range N, f (n • α)‖ ≤ ∑ n ∈ range N, ‖f (n • α)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, ‖f‖ := sum_le_sum fun n _ => f.norm_coe_le_norm _
    _ = ‖f‖ * N := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma norm_integral_le (f : C(𝕋, ℂ)) : ‖∫ x, f x ∂haarAddCircle‖ ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 1))
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa using this

/-- **Weyl's equidistribution theorem**: for irrational `α` and every continuous
`f : ℝ/ℤ → ℂ`, `(1/N) ∑_{n < N} f(n α) → ∫ f`. -/
theorem tendsto_avg {α : ℝ} (hα : Irrational α) (f : C(𝕋, ℂ)) :
    Tendsto (avg (α : 𝕋) f) atTop (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  -- the claim holds on the span of the characters
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := 1))),
      Tendsto (avg (α : 𝕋) g) atTop (𝓝 (∫ x, g x ∂haarAddCircle)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      rw [integral_fourier]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        simp only [avg, fourier_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
        rw [div_self (by exact_mod_cast hN.ne')]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]; exact tendsto_avg_fourier hα hk
    | zero =>
      have h0 : avg (α : 𝕋) 0 = fun _ => 0 := funext fun N => by simp [avg]
      rw [h0, ContinuousMap.coe_zero, Pi.zero_def, integral_zero]
      exact tendsto_const_nhds
    | add g h _ _ hg hh =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (integrable g) (integrable h)]
      exact (hg.add hh).congr fun N => (avg_add _ g h N).symm
    | smul c g _ hg =>
      simp only [ContinuousMap.smul_apply, integral_smul]
      exact (hg.const_mul c).congr fun N => (avg_smul _ c g N).symm
  -- and passes to the uniform closure
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := 1))) : Set C(𝕋, ℂ)) := by
    have h := span_fourier_closure_eq_top (T := 1)
    have h2 : f ∈ (Submodule.span ℂ (Set.range (fourier (T := 1)))).topologicalClosure := by
      rw [h]; trivial
    exact h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [dist_eq_norm] at h1 hfg ⊢
  have e : avg (α : 𝕋) f N - ∫ x, f x ∂haarAddCircle =
      avg (α : 𝕋) (f - g) N + (avg (α : 𝕋) g N - ∫ x, g x ∂haarAddCircle) -
        ∫ x, (f - g) x ∂haarAddCircle := by
    have ha : avg (α : 𝕋) (f - g) N = avg (α : 𝕋) f N - avg (α : 𝕋) g N := by
      simp only [avg, ContinuousMap.sub_apply, sum_sub_distrib, sub_div]
    rw [ha, ContinuousMap.coe_sub, Pi.sub_def, integral_sub (integrable f) (integrable g)]
    ring
  rw [e]
  calc _ ≤ ‖avg (α : 𝕋) (f - g) N + (avg (α : 𝕋) g N - ∫ x, g x ∂haarAddCircle)‖ +
        ‖∫ x, (f - g) x ∂haarAddCircle‖ := norm_sub_le _ _
    _ ≤ ‖avg (α : 𝕋) (f - g) N‖ + ‖avg (α : 𝕋) g N - ∫ x, g x ∂haarAddCircle‖ +
        ‖∫ x, (f - g) x ∂haarAddCircle‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (norm_avg_le _ _ _).trans_lt hfg
        · exact (norm_integral_le _).trans_lt hfg
    _ = ε := by ring

end WeylEquidistribution
