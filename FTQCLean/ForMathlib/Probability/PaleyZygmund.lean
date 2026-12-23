/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second-moment inequalities: Paley–Zygmund and Cantelli

On a finite probability space (weights `w ≥ 0` summing to `1`), with `E f = ∑ w i f i`:

* `PaleyZygmund.paley_zygmund`: for `X ≥ 0` and `θ ∈ [0, 1]`,
  `(1 - θ)² (E X)² ≤ E[X²] · P(X > θ E X)`;
* `PaleyZygmund.second_moment`: the **second-moment method** `(E X)² ≤ E[X²] · P(X > 0)`;
* `PaleyZygmund.prob_zero_le`: `P(X = 0) ≤ Var X / (E X)²` (Chebyshev form);
* `PaleyZygmund.cantelli`: **Cantelli's one-sided inequality**
  `P(X - E X ≥ t) ≤ Var X / (Var X + t²)` for `t > 0`.
-/

open Finset

namespace PaleyZygmund

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

/-- Expectation. -/
def E (f : Ω → ℝ) : ℝ := ∑ i, w i * f i

/-- Probability of an event. -/
noncomputable def P (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ i ∈ univ.filter A, w i

/-- Variance. -/
def Var (X : Ω → ℝ) : ℝ := E w fun i => (X i - E w X) ^ 2

variable {w}

/-- **Paley–Zygmund inequality.** -/
theorem paley_zygmund (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {X : Ω → ℝ} (hX : ∀ i, 0 ≤ X i)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * E w X ^ 2 ≤ E w (fun i => X i ^ 2) * P w (fun i => θ * E w X < X i) := by
  classical
  set μ := E w X
  have hμ : 0 ≤ μ := sum_nonneg fun i _ => mul_nonneg (hw i) (hX i)
  set A := univ.filter fun i => θ * μ < X i
  -- split the mean
  have hsplit : μ ≤ θ * μ + ∑ i ∈ A, w i * X i := by
    have h := sum_filter_add_sum_filter_not univ (fun i => θ * μ < X i) fun i => w i * X i
    have hc : ∑ i ∈ univ.filter (fun i => ¬ θ * μ < X i), w i * X i ≤ θ * μ := by
      calc _ ≤ ∑ i ∈ univ.filter (fun i => ¬ θ * μ < X i), w i * (θ * μ) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (not_lt.mp (mem_filter.mp hi).2) (hw i)
        _ = (∑ i ∈ univ.filter (fun i => ¬ θ * μ < X i), w i) * (θ * μ) := by rw [sum_mul]
        _ ≤ 1 * (θ * μ) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hθ0 hμ)
            rw [← hw1]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hw i
        _ = θ * μ := one_mul _
    have : μ = ∑ i ∈ A, w i * X i + ∑ i ∈ univ.filter (fun i => ¬ θ * μ < X i), w i * X i :=
      h.symm
    linarith
  -- Cauchy–Schwarz on `A`
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * X i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * X i) = w i * X i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * X i) ^ 2 = w i * X i ^ 2 := fun i => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at hcs
  have hA2 : ∑ i ∈ A, w i * X i ^ 2 ≤ E w fun i => X i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (hw i) (sq_nonneg _)
  have hPA : 0 ≤ ∑ i ∈ A, w i := sum_nonneg fun i _ => hw i
  have h1 : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith) hμ
  have h2 : (1 - θ) * μ ≤ ∑ i ∈ A, w i * X i := by linarith
  have : ((1 - θ) * μ) ^ 2 ≤ (∑ i ∈ A, w i * X i) ^ 2 := pow_le_pow_left₀ h1 h2 2
  calc (1 - θ) ^ 2 * μ ^ 2 = ((1 - θ) * μ) ^ 2 := by ring
    _ ≤ (∑ i ∈ A, w i) * ∑ i ∈ A, w i * X i ^ 2 := this.trans hcs
    _ ≤ (∑ i ∈ A, w i) * E w (fun i => X i ^ 2) := mul_le_mul_of_nonneg_left hA2 hPA
    _ = _ := by rw [mul_comm]; rfl

/-- **Second-moment method**: `(E X)² ≤ E[X²] · P(X > 0)` for `X ≥ 0`. -/
theorem second_moment (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {X : Ω → ℝ}
    (hX : ∀ i, 0 ≤ X i) : E w X ^ 2 ≤ E w (fun i => X i ^ 2) * P w (fun i => 0 < X i) := by
  simpa using paley_zygmund hw hw1 hX le_rfl zero_le_one

theorem E_sub_mean (hw1 : ∑ i, w i = 1) (X : Ω → ℝ) : E w (fun i => X i - E w X) = 0 := by
  simp only [E, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul, sub_self]

/-- **Cantelli's inequality.** -/
theorem cantelli (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    P w (fun i => t ≤ X i - E w X) ≤ Var w X / (Var w X + t ^ 2) := by
  classical
  set μ := E w X
  set σ2 := Var w X
  have hσ : 0 ≤ σ2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  set u := σ2 / t
  have hu : 0 ≤ u := div_nonneg hσ ht.le
  have htu : 0 < t + u := by linarith
  -- Markov for `(X - μ + u)²`
  have hm : ∀ i, t ≤ X i - μ → 1 ≤ (X i - μ + u) ^ 2 / (t + u) ^ 2 := fun i h => by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ htu.le (by linarith) 2
  have hP : P w (fun i => t ≤ X i - μ) ≤ E w fun i => (X i - μ + u) ^ 2 / (t + u) ^ 2 := by
    calc P w (fun i => t ≤ X i - μ)
        ≤ ∑ i ∈ univ.filter (fun i => t ≤ X i - μ), w i * ((X i - μ + u) ^ 2 / (t + u) ^ 2) := by
          unfold P
          refine sum_le_sum fun i hi => ?_
          have := hm i (mem_filter.mp hi).2
          nlinarith [hw i]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          mul_nonneg (hw i) (by positivity)
  have hE : (E w fun i => (X i - μ + u) ^ 2 / (t + u) ^ 2) = (σ2 + u ^ 2) / (t + u) ^ 2 := by
    have h0 : ∑ i, w i * (X i - μ) = 0 := E_sub_mean hw1 X
    simp only [E]
    have : ∀ i, w i * ((X i - μ + u) ^ 2 / (t + u) ^ 2) =
        (w i * (X i - μ) ^ 2 + 2 * u * (w i * (X i - μ)) + u ^ 2 * w i) / (t + u) ^ 2 :=
      fun i => by ring
    rw [sum_congr rfl fun i _ => this i, ← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, h0, hw1, mul_zero, add_zero, mul_one]
    rfl
  rw [hE] at hP
  refine hP.trans (le_of_eq ?_)
  by_cases h0 : σ2 = 0
  · simp only [u, h0, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_add]
  · have hσ' : 0 < σ2 := lt_of_le_of_ne hσ (Ne.symm h0)
    simp only [u]
    field_simp
    ring

/-- **Chebyshev form of the second-moment method**: `P(X = 0) ≤ Var X / (E X)²`. -/
theorem prob_zero_le (hw : ∀ i, 0 ≤ w i) (X : Ω → ℝ)
    (hμ : 0 < E w X) : P w (fun i => X i = 0) ≤ Var w X / E w X ^ 2 := by
  classical
  have h : ∀ i, X i = 0 → 1 ≤ (X i - E w X) ^ 2 / E w X ^ 2 := fun i hi => by
    rw [hi, zero_sub, neg_sq, div_self (by positivity)]
  unfold P Var E
  rw [sum_div]
  calc ∑ i ∈ univ.filter (fun i => X i = 0), w i
      ≤ ∑ i ∈ univ.filter (fun i => X i = 0), w i * (X i - E w X) ^ 2 / E w X ^ 2 := by
        refine sum_le_sum fun i hi => ?_
        have := h i (mem_filter.mp hi).2
        rw [mul_div_assoc]; nlinarith [hw i]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)

end PaleyZygmund
