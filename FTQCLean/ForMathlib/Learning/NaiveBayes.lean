/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Naive Bayes is a linear classifier

A Bernoulli naive Bayes model on binary features `x : ι → Bool` has a class prior `π` and
independent features: under class `1`, feature `i` is on with probability `p i`; under class `0`,
with probability `q i`. Its posterior probability of class `1` is
`π L_p(x) / (π L_p(x) + (1 - π) L_q(x))`, where `L_θ(x) = ∏ᵢ θᵢ^{xᵢ} (1 - θᵢ)^{1 - xᵢ}`.

* `NaiveBayes.posterior_eq_sigmoid`: the posterior is `σ(⟨w, x⟩ + b)` with explicit weights
  `wᵢ = log(pᵢ / qᵢ) - log((1 - pᵢ) / (1 - qᵢ))` and bias
  `b = log(π / (1 - π)) + ∑ᵢ log((1 - pᵢ) / (1 - qᵢ))`: naive Bayes is a logistic-regression
  model.
* `NaiveBayes.classify_iff`: the Bayes decision `posterior ≥ 1/2` is the linear threshold rule
  `⟨w, x⟩ + b ≥ 0`.
* `NaiveBayes.sigmoid_log_sub`: the basic identity `A / (A + B) = σ(log A - log B)`.

## References

* T. M. Mitchell, *Machine Learning*, McGraw-Hill (1997), §6.9.
* A. Y. Ng, M. I. Jordan, *On discriminative vs. generative classifiers*, NeurIPS 14 (2001).
-/

open Real Finset

namespace NaiveBayes

variable {ι : Type*} [Fintype ι]

/-- The indicator of a Boolean feature. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The class-conditional likelihood of the feature vector `x`. -/
noncomputable def lik (θ : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, if x i then θ i else 1 - θ i

/-- A parameter vector with entries in `(0, 1)`. -/
def IsProb (θ : ι → ℝ) : Prop := ∀ i, 0 < θ i ∧ θ i < 1

theorem lik_pos {θ : ι → ℝ} (hθ : IsProb θ) (x : ι → Bool) : 0 < lik θ x := by
  refine prod_pos fun i _ => ?_
  obtain ⟨h0, h1⟩ := hθ i
  split_ifs <;> linarith

/-- The posterior probability of class `1`. -/
noncomputable def posterior (π : ℝ) (p q : ι → ℝ) (x : ι → Bool) : ℝ :=
  π * lik p x / (π * lik p x + (1 - π) * lik q x)

/-- The weights of the equivalent linear classifier. -/
noncomputable def weight (p q : ι → ℝ) (i : ι) : ℝ :=
  log (p i / q i) - log ((1 - p i) / (1 - q i))

/-- The bias of the equivalent linear classifier. -/
noncomputable def bias (π : ℝ) (p q : ι → ℝ) : ℝ :=
  log (π / (1 - π)) + ∑ i, log ((1 - p i) / (1 - q i))

/-- `A / (A + B) = σ(log A - log B)` for `A, B > 0`. -/
theorem sigmoid_log_sub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    sigmoid (log A - log B) = A / (A + B) := by
  rw [sigmoid_def, neg_sub, exp_sub, exp_log hA, exp_log hB, ← one_div,
    one_add_div hA.ne', one_div_div]

theorem log_lik {θ : ι → ℝ} (hθ : IsProb θ) (x : ι → Bool) :
    log (lik θ x) = ∑ i, if x i then log (θ i) else log (1 - θ i) := by
  rw [lik, log_prod]
  · exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  · intro i _
    obtain ⟨h0, h1⟩ := hθ i
    split_ifs <;> linarith

/-- **The log-likelihood ratio is affine in the features.** -/
theorem log_lik_ratio {p q : ι → ℝ} (hp : IsProb p) (hq : IsProb q) (x : ι → Bool) :
    log (lik p x) - log (lik q x) =
      ∑ i, weight p q i * ind (x i) + ∑ i, log ((1 - p i) / (1 - q i)) := by
  rw [log_lik hp, log_lik hq, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨p0, p1⟩ := hp i
  obtain ⟨q0, q1⟩ := hq i
  rw [weight, log_div p0.ne' q0.ne', log_div (by linarith) (by linarith)]
  cases x i <;> simp [ind]

/-- **Naive Bayes is logistic regression**: its posterior is `σ(⟨w, x⟩ + b)`. -/
theorem posterior_eq_sigmoid {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ι → ℝ}
    (hp : IsProb p) (hq : IsProb q) (x : ι → Bool) :
    posterior π p q x = sigmoid (∑ i, weight p q i * ind (x i) + bias π p q) := by
  have hA : 0 < π * lik p x := mul_pos hπ0 (lik_pos hp x)
  have hB : 0 < (1 - π) * lik q x := mul_pos (by linarith) (lik_pos hq x)
  rw [posterior, ← sigmoid_log_sub hA hB]
  congr 1
  rw [log_mul hπ0.ne' (lik_pos hp x).ne', log_mul (by linarith) (lik_pos hq x).ne', bias,
    log_div hπ0.ne' (by linarith)]
  have := log_lik_ratio hp hq x
  linarith

/-- **The naive Bayes decision rule is a linear threshold**: the posterior of class `1` is at
least `1/2` iff `⟨w, x⟩ + b ≥ 0`. -/
theorem classify_iff {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ι → ℝ}
    (hp : IsProb p) (hq : IsProb q) (x : ι → Bool) :
    1 / 2 ≤ posterior π p q x ↔ 0 ≤ ∑ i, weight p q i * ind (x i) + bias π p q := by
  rw [posterior_eq_sigmoid hπ0 hπ1 hp hq, one_div, ← sigmoid_zero, sigmoid_le_iff]

omit [Fintype ι] in
/-- A feature that is more likely under class `1` has positive weight. -/
theorem weight_pos {p q : ι → ℝ} (hp : IsProb p) (hq : IsProb q) {i : ι} (h : q i < p i) :
    0 < weight p q i := by
  obtain ⟨p0, p1⟩ := hp i
  obtain ⟨q0, q1⟩ := hq i
  rw [weight, log_div p0.ne' q0.ne', log_div (by linarith) (by linarith)]
  have h1 := log_lt_log q0 h
  have h2 := log_lt_log (by linarith : 0 < 1 - p i) (by linarith : 1 - p i < 1 - q i)
  linarith

/-- Turning on a feature with positive weight raises the posterior. -/
theorem posterior_mono {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ι → ℝ}
    (hp : IsProb p) (hq : IsProb q) {x y : ι → Bool}
    (hxy : ∀ i, ind (x i) ≤ ind (y i)) (hw : ∀ i, 0 ≤ weight p q i) :
    posterior π p q x ≤ posterior π p q y := by
  rw [posterior_eq_sigmoid hπ0 hπ1 hp hq, posterior_eq_sigmoid hπ0 hπ1 hp hq]
  refine sigmoid_le (add_le_add_left (sum_le_sum fun i _ => ?_) _)
  exact mul_le_mul_of_nonneg_left (hxy i) (hw i)

end NaiveBayes
