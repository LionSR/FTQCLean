/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WeylEquidistribution

/-!
# Weyl's criterion

A sequence `x : ℕ → ℝ/ℤ` is *equidistributed* if `(1/N) ∑_{n < N} f(x n) → ∫ f` for every
continuous `f`. **Weyl's criterion**: this holds iff the Weyl sums
`(1/N) ∑_{n < N} e(k x n)` tend to `0` for every nonzero `k`. One direction is the case
`f = e_k`; the other extends linearly to trigonometric polynomials and then, by an `ε/3`
argument, to their uniform closure (`span_fourier_closure_eq_top`).

## Main results

* `WeylCriterion.equidistributed_iff`: Weyl's criterion.
* `WeylCriterion.equidistributed_linear`: `n α + β` is equidistributed for irrational `α`.
-/

open MeasureTheory Filter Topology Finset AddCircle

namespace WeylCriterion

local notation "𝕋" => AddCircle (1 : ℝ)

open WeylEquidistribution in
/-- The average `(1/N) ∑_{n < N} f (x n)` along a sequence `x` in `ℝ/ℤ`. -/
noncomputable def avg (x : ℕ → 𝕋) (f : C(𝕋, ℂ)) (N : ℕ) : ℂ := (∑ n ∈ range N, f (x n)) / N

/-- A sequence in `ℝ/ℤ` is equidistributed if its averages of every continuous function
converge to the Haar integral. -/
def Equidistributed (x : ℕ → 𝕋) : Prop :=
  ∀ f : C(𝕋, ℂ), Tendsto (avg x f) atTop (𝓝 (∫ y, f y ∂haarAddCircle))

lemma avg_add (x : ℕ → 𝕋) (f g : C(𝕋, ℂ)) (N : ℕ) :
    avg x (f + g) N = avg x f N + avg x g N := by
  simp only [avg, ContinuousMap.add_apply, sum_add_distrib, add_div]

lemma avg_smul (x : ℕ → 𝕋) (c : ℂ) (f : C(𝕋, ℂ)) (N : ℕ) : avg x (c • f) N = c * avg x f N := by
  simp only [avg, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

lemma avg_sub (x : ℕ → 𝕋) (f g : C(𝕋, ℂ)) (N : ℕ) :
    avg x (f - g) N = avg x f N - avg x g N := by
  simp only [avg, ContinuousMap.sub_apply, sum_sub_distrib, sub_div]

lemma norm_avg_le (x : ℕ → 𝕋) (f : C(𝕋, ℂ)) (N : ℕ) : ‖avg x f N‖ ≤ ‖f‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg]
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
  calc ‖∑ n ∈ range N, f (x n)‖ ≤ ∑ n ∈ range N, ‖f (x n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, ‖f‖ := sum_le_sum fun n _ => f.norm_coe_le_norm _
    _ = ‖f‖ * N := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma avg_fourier_zero (x : ℕ → 𝕋) :
    Tendsto (avg x (fourier 0)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [avg, fourier_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [div_self (by exact_mod_cast hN.ne')]

/-- **Weyl's criterion**: a sequence is equidistributed in `ℝ/ℤ` iff its Weyl sums
`(1/N) ∑_{n < N} e(k x_n)` tend to `0` for every `k ≠ 0`. -/
theorem equidistributed_iff (x : ℕ → 𝕋) :
    Equidistributed x ↔ ∀ k : ℤ, k ≠ 0 → Tendsto (avg x (fourier k)) atTop (𝓝 0) := by
  constructor
  · intro h k hk
    have := h (fourier k)
    rwa [WeylEquidistribution.integral_fourier, ite_eq_right_of_eq_false _ _ (eq_false hk)]
      at this
  intro hk f
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := 1))),
      Tendsto (avg x g) atTop (𝓝 (∫ y, g y ∂haarAddCircle)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      rw [WeylEquidistribution.integral_fourier]
      by_cases h0 : k = 0
      · subst h0
        simp only [↓reduceIte]
        exact avg_fourier_zero x
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact hk k h0
    | zero =>
      have h0 : avg x 0 = fun _ => 0 := funext fun N => by simp [avg]
      rw [h0, ContinuousMap.coe_zero, Pi.zero_def, integral_zero]
      exact tendsto_const_nhds
    | add g h _ _ hg hh =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (WeylEquidistribution.integrable g) (WeylEquidistribution.integrable h)]
      exact (hg.add hh).congr fun N => (avg_add _ g h N).symm
    | smul c g _ hg =>
      simp only [ContinuousMap.smul_apply, integral_smul]
      exact (hg.const_mul c).congr fun N => (avg_smul _ c g N).symm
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
  have e : avg x f N - ∫ y, f y ∂haarAddCircle =
      avg x (f - g) N + (avg x g N - ∫ y, g y ∂haarAddCircle) -
        ∫ y, (f - g) y ∂haarAddCircle := by
    rw [avg_sub, ContinuousMap.coe_sub, Pi.sub_def,
      integral_sub (WeylEquidistribution.integrable f) (WeylEquidistribution.integrable g)]
    ring
  rw [e]
  calc _ ≤ ‖avg x (f - g) N + (avg x g N - ∫ y, g y ∂haarAddCircle)‖ +
        ‖∫ y, (f - g) y ∂haarAddCircle‖ := norm_sub_le _ _
    _ ≤ ‖avg x (f - g) N‖ + ‖avg x g N - ∫ y, g y ∂haarAddCircle‖ +
        ‖∫ y, (f - g) y ∂haarAddCircle‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (norm_avg_le _ _ _).trans_lt hfg
        · exact (WeylEquidistribution.norm_integral_le _).trans_lt hfg
    _ = ε := by ring

lemma fourier_add_apply (k : ℤ) (a b : 𝕋) : fourier k (a + b) = fourier k a * fourier k b := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

lemma fourier_sub_apply (k : ℤ) (a b : 𝕋) :
    fourier k (a - b) = fourier k a * (starRingEnd ℂ) (fourier k b) := by
  rw [sub_eq_add_neg, fourier_add_apply, ← fourier_neg]
  congr 1
  rw [fourier_apply, fourier_apply, neg_smul, smul_neg]

/-- Linear sequences `n α + β` with `α` irrational are equidistributed. -/
theorem equidistributed_linear {α : ℝ} (hα : Irrational α) (β : 𝕋) :
    Equidistributed fun n => n • (α : 𝕋) + β := by
  rw [equidistributed_iff]
  intro k hk
  have h := (WeylEquidistribution.tendsto_avg_fourier hα hk).const_mul (fourier k β)
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  simp only [avg, WeylEquidistribution.avg, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [fourier_add_apply, mul_comm]

end WeylCriterion
