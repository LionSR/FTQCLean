/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.NaiveBayes
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian discriminant analysis

Two classes with prior `p` for class `1` and class-conditional densities `N(μ₀, v₀)`, `N(μ₁, v₁)`
on the real line. The Bayes posterior of class `1` is
`P(1 | x) = p f₁(x) / (p f₁(x) + (1 - p) f₀(x))`.

* `LDA.log_gaussianPDFReal`: `log f(x) = -½ log(2π v) - (x - μ)² / (2v)`.
* `LDA.posterior_eq_qda` (**QDA**): the posterior is `σ(q(x))` with an explicit quadratic `q`.
* `LDA.posterior_eq_lda` (**LDA**): with a shared variance `v` the quadratic terms cancel and
  `P(1 | x) = σ(w x + b)` with `w = (μ₁ - μ₀) / v` and
  `b = log(p / (1 - p)) - (μ₁² - μ₀²) / (2v)`: the generative Gaussian model induces a logistic
  regression.
* `LDA.classify_iff_midpoint`: with equal priors and `μ₀ < μ₁`, the Bayes rule assigns class `1`
  exactly when `x ≥ (μ₀ + μ₁) / 2`.

## References

* R. A. Fisher, *The use of multiple measurements in taxonomic problems*, Ann. Eugenics 7
  (1936), 179–188.
* T. Hastie, R. Tibshirani, J. Friedman, *The Elements of Statistical Learning*, §4.3.
-/

open Real ProbabilityTheory NNReal

namespace LDA

/-- The Bayes posterior of class `1`. -/
noncomputable def posterior (p μ₀ μ₁ : ℝ) (v₀ v₁ : ℝ≥0) (x : ℝ) : ℝ :=
  p * gaussianPDFReal μ₁ v₁ x / (p * gaussianPDFReal μ₁ v₁ x + (1 - p) * gaussianPDFReal μ₀ v₀ x)

theorem log_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    log (gaussianPDFReal μ v x) = -(log (2 * π * v)) / 2 - (x - μ) ^ 2 / (2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [gaussianPDFReal, log_mul (by positivity) (exp_pos _).ne', log_exp, log_inv,
    log_sqrt (by positivity)]
  ring

/-- **Quadratic discriminant analysis.** -/
theorem posterior_eq_qda {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (μ₀ μ₁ : ℝ) {v₀ v₁ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (x : ℝ) :
    posterior p μ₀ μ₁ v₀ v₁ x = sigmoid (log (p / (1 - p)) + (log (v₀ / v₁)) / 2 +
      (x - μ₀) ^ 2 / (2 * v₀) - (x - μ₁) ^ 2 / (2 * v₁)) := by
  have h₁ := gaussianPDFReal_pos μ₁ v₁ x hv₁
  have h₀ := gaussianPDFReal_pos μ₀ v₀ x hv₀
  have hv₀' : (0 : ℝ) < v₀ := by positivity
  have hv₁' : (0 : ℝ) < v₁ := by positivity
  rw [posterior, ← NaiveBayes.sigmoid_log_sub (mul_pos hp0 h₁) (mul_pos (by linarith) h₀)]
  congr 1
  rw [log_mul hp0.ne' h₁.ne', log_mul (by linarith) h₀.ne', log_gaussianPDFReal _ hv₁,
    log_gaussianPDFReal _ hv₀, log_div hp0.ne' (by linarith), log_div hv₀'.ne' hv₁'.ne',
    log_mul (by positivity) hv₀'.ne', log_mul (by positivity) hv₁'.ne']
  ring

/-- **Linear discriminant analysis**: with a shared variance the posterior is logistic in `x`. -/
theorem posterior_eq_lda {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (μ₀ μ₁ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (x : ℝ) :
    posterior p μ₀ μ₁ v v x =
      sigmoid ((μ₁ - μ₀) / v * x + (log (p / (1 - p)) - (μ₁ ^ 2 - μ₀ ^ 2) / (2 * v))) := by
  rw [posterior_eq_qda hp0 hp1 μ₀ μ₁ hv hv x]
  have hv' : (v : ℝ) ≠ 0 := by positivity
  congr 1
  rw [div_self hv', log_one]
  field_simp
  ring

/-- **The midpoint rule**: with equal priors and `μ₀ < μ₁`, the Bayes classifier picks class `1`
iff `x` is at least the midpoint of the means. -/
theorem classify_iff_midpoint {μ₀ μ₁ : ℝ} (h : μ₀ < μ₁) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    1 / 2 ≤ posterior (1 / 2) μ₀ μ₁ v v x ↔ (μ₀ + μ₁) / 2 ≤ x := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [posterior_eq_lda (by norm_num) (by norm_num) μ₀ μ₁ hv x, one_div, ← sigmoid_zero,
    sigmoid_le_iff]
  norm_num
  rw [← sub_nonneg, ← sub_nonneg (a := x)]
  have : (μ₁ - μ₀) / v * x - (μ₁ ^ 2 - μ₀ ^ 2) / (2 * v) =
      (μ₁ - μ₀) / v * (x - (μ₀ + μ₁) / 2) := by
    field_simp
    ring
  rw [this]
  constructor
  · intro hx
    by_contra hneg
    have : (μ₁ - μ₀) / v * (x - (μ₀ + μ₁) / 2) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (by linarith) hv') (by linarith)
    linarith
  · intro hx
    exact mul_nonneg (div_pos (by linarith) hv').le hx

end LDA
