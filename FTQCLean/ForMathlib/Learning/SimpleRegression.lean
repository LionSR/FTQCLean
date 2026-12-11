/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.RankCorrelation

/-!
# Simple linear regression

For data `(xᵢ, yᵢ)`, `i < n`, with means `x̄, ȳ` and centered sums of squares and products
`Sxx = ∑ (xᵢ - x̄)²`, `Sxy = ∑ (xᵢ - x̄)(yᵢ - ȳ)`, `Syy = ∑ (yᵢ - ȳ)²`, the least-squares line is
`ŷ = a + b x` with slope `b = Sxy / Sxx` and intercept `a = ȳ - b x̄`.

* `SimpleRegression.sum_resid`, `SimpleRegression.sum_mul_resid`: the normal equations, i.e.
  the residuals sum to zero and are orthogonal to `x`.
* `SimpleRegression.sse_add` (**optimality**): for every line `a' + b' x`,
  `∑ (yᵢ - a' - b' xᵢ)² = SSE + ∑ ((a - a') + (b - b') xᵢ)²`, so `(a, b)` minimizes the squared
  error (`SimpleRegression.isMin`).
* `SimpleRegression.sse_eq`: `SSE = Syy - Sxy² / Sxx`.
* `SimpleRegression.anova` (**analysis of variance**): `Syy = SSR + SSE`, with the regression sum
  of squares `SSR = ∑ (ŷᵢ - ȳ)² = Sxy² / Sxx`.
* `SimpleRegression.rsq_eq`: the coefficient of determination `R² = SSR / Syy` is the squared
  Pearson correlation.

## References

* F. Galton, *Regression towards mediocrity in hereditary stature*, J. Anthropol. Inst. 15
  (1886), 246–263.
* S. Weisberg, *Applied Linear Regression*, 4th ed., Wiley (2014), Ch. 2.
-/

open Finset RankCorrelation

namespace SimpleRegression

variable {n : ℕ}

/-- The sample mean. -/
noncomputable def mean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The least-squares slope. -/
noncomputable def slope (x y : Fin n → ℝ) : ℝ := cov x y / cov x x

/-- The least-squares intercept. -/
noncomputable def icept (x y : Fin n → ℝ) : ℝ := mean y - slope x y * mean x

/-- The residuals. -/
noncomputable def resid (x y : Fin n → ℝ) (i : Fin n) : ℝ := y i - icept x y - slope x y * x i

/-- The residual sum of squares. -/
noncomputable def sse (x y : Fin n → ℝ) : ℝ := ∑ i, resid x y i ^ 2

theorem sum_sub_mean (hn : (n : ℝ) ≠ 0) (x : Fin n → ℝ) : ∑ i, (x i - mean x) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp
  ring

theorem cov_def (x y : Fin n → ℝ) : cov x y = ∑ i, (x i - mean x) * (y i - mean y) := rfl

theorem resid_eq (x y : Fin n → ℝ) (i : Fin n) :
    resid x y i = (y i - mean y) - slope x y * (x i - mean x) := by
  rw [resid, icept]; ring

/-- **The residuals sum to zero.** -/
theorem sum_resid (hn : (n : ℝ) ≠ 0) (x y : Fin n → ℝ) : ∑ i, resid x y i = 0 := by
  simp only [resid_eq, sum_sub_distrib, ← mul_sum, sum_sub_mean hn, mul_zero, sub_zero]

/-- **The residuals are orthogonal to the centered regressor.** -/
theorem sum_centered_mul_resid (x y : Fin n → ℝ) (hx : cov x x ≠ 0) :
    ∑ i, (x i - mean x) * resid x y i = 0 := by
  have h0 : ∑ i, (x i - mean x) * resid x y i = ∑ i, (x i - mean x) * (y i - mean y) -
      ∑ i, (x i - mean x) * (slope x y * (x i - mean x)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [resid_eq]; ring
  rw [h0]
  have : ∑ i, (x i - mean x) * (slope x y * (x i - mean x)) = slope x y * cov x x := by
    rw [cov_def, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this, ← cov_def, slope, div_mul_cancel₀ _ hx, sub_self]

/-- **The residuals are orthogonal to the regressor.** -/
theorem sum_mul_resid (hn : (n : ℝ) ≠ 0) (x y : Fin n → ℝ) (hx : cov x x ≠ 0) :
    ∑ i, x i * resid x y i = 0 := by
  have h := sum_centered_mul_resid x y hx
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_resid hn, mul_zero, sub_zero] at h
  exact h

/-- **Optimality of the least-squares line** (Pythagoras). -/
theorem sse_add (hn : (n : ℝ) ≠ 0) (x y : Fin n → ℝ) (hx : cov x x ≠ 0) (a' b' : ℝ) :
    ∑ i, (y i - a' - b' * x i) ^ 2 =
      sse x y + ∑ i, ((icept x y - a') + (slope x y - b') * x i) ^ 2 := by
  have h : ∀ i, (y i - a' - b' * x i) ^ 2 = resid x y i ^ 2 +
      ((icept x y - a') + (slope x y - b') * x i) ^ 2 +
      2 * ((icept x y - a') * resid x y i + (slope x y - b') * (x i * resid x y i)) := by
    intro i; rw [resid]; ring
  simp only [h, sum_add_distrib, ← mul_sum, sum_resid hn, sum_mul_resid hn x y hx, mul_zero,
    add_zero, sse]

theorem isMin (hn : (n : ℝ) ≠ 0) (x y : Fin n → ℝ) (hx : cov x x ≠ 0) (a' b' : ℝ) :
    sse x y ≤ ∑ i, (y i - a' - b' * x i) ^ 2 := by
  rw [sse_add hn x y hx]
  have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ((icept x y - a') + (slope x y - b') * x i)
  linarith

/-- The regression sum of squares `∑ (ŷᵢ - ȳ)²`. -/
noncomputable def ssr (x y : Fin n → ℝ) : ℝ := ∑ i, (icept x y + slope x y * x i - mean y) ^ 2

theorem ssr_eq (x y : Fin n → ℝ) (hx : cov x x ≠ 0) : ssr x y = cov x y ^ 2 / cov x x := by
  have : ∀ i, (icept x y + slope x y * x i - mean y) ^ 2 =
      slope x y ^ 2 * (x i - mean x) ^ 2 := fun i => by rw [icept]; ring
  rw [ssr]
  simp only [this, ← mul_sum]
  have hc : ∑ i, (x i - mean x) ^ 2 = cov x x := by
    rw [cov_def]; exact sum_congr rfl fun i _ => by ring
  rw [hc, slope]
  field_simp

/-- **The residual sum of squares.** -/
theorem sse_eq (x y : Fin n → ℝ) (hx : cov x x ≠ 0) :
    sse x y = cov y y - cov x y ^ 2 / cov x x := by
  have h : ∀ i, resid x y i ^ 2 = (y i - mean y) ^ 2 - 2 * slope x y * ((x i - mean x) *
      (y i - mean y)) + slope x y ^ 2 * (x i - mean x) ^ 2 := fun i => by rw [resid_eq]; ring
  have hc : ∑ i, (x i - mean x) ^ 2 = cov x x := by
    rw [cov_def]; exact sum_congr rfl fun i _ => by ring
  have hy : ∑ i, (y i - mean y) ^ 2 = cov y y := by
    rw [cov_def]; exact sum_congr rfl fun i _ => by ring
  rw [sse]
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc, hy, ← cov_def, slope]
  field_simp
  ring

/-- **ANOVA decomposition**: `Syy = SSR + SSE`. -/
theorem anova (x y : Fin n → ℝ) (hx : cov x x ≠ 0) : cov y y = ssr x y + sse x y := by
  rw [ssr_eq x y hx, sse_eq x y hx]; ring

/-- **`R²` is the squared correlation.** -/
theorem rsq_eq (x y : Fin n → ℝ) (hx : 0 < cov x x) (hy : 0 < cov y y) :
    ssr x y / cov y y = corr x y ^ 2 := by
  rw [ssr_eq x y hx.ne', corr, div_pow, Real.sq_sqrt (mul_nonneg hx.le hy.le)]
  field_simp

end SimpleRegression
