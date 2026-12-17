/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Leave-one-out cross-validation and the jackknife

For a sample `x₁, …, xₙ` (`n ≥ 2`) with mean `m`, let `m₋ᵢ` be the mean with `xᵢ` left out.

* `LeaveOneOut.sub_looMean`: the leave-one-out residual is an inflated residual,
  `xᵢ - m₋ᵢ = n/(n-1) (xᵢ - m)`, hence `LeaveOneOut.cv_eq`: the LOO cross-validation error is
  `(n/(n-1))² · (1/n) ∑ (xᵢ - m)²`, computable from a single fit.
* `LeaveOneOut.pseudo`: the jackknife pseudo-values `n m - (n-1) m₋ᵢ` of the mean are the data
  themselves, `LeaveOneOut.mean_looMean`: the leave-one-out means average to `m`, and
  `LeaveOneOut.jackknife_var` (**Tukey**): the jackknife variance estimate
  `(n-1)/n ∑ (m₋ᵢ - m)²` equals `s²/n`, the usual unbiased estimate of `Var(m)`.
* `LeaveOneOut.press` (**PRESS shortcut**): for least squares through the origin,
  `β = ∑ xy / ∑ x²`, the leave-one-out residual is `(yᵢ - β xᵢ) / (1 - hᵢ)` with leverage
  `hᵢ = xᵢ² / ∑ x²`.

## References

* D. M. Allen, *The relationship between variable selection and data augmentation and a method
  for prediction*, Technometrics 16 (1974), 125–127.
* J. W. Tukey, *Bias and confidence in not-quite large samples*, Ann. Math. Statist. 29 (1958).
* M. Stone, *Cross-validatory choice and assessment of statistical predictions*,
  J. R. Stat. Soc. B 36 (1974), 111–147.
-/

open Finset

namespace LeaveOneOut

variable {n : ℕ}

/-- The sample mean. -/
noncomputable def mean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The mean with the `i`-th point left out. -/
noncomputable def looMean (x : Fin n → ℝ) (i : Fin n) : ℝ := (∑ j, x j - x i) / (n - 1)

theorem n_sub_one_ne (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem n_ne (hn : 2 ≤ n) : (n : ℝ) ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **The leave-one-out residual is the inflated residual.** -/
theorem sub_looMean (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    x i - looMean x i = n / (n - 1) * (x i - mean x) := by
  have h1 := n_sub_one_ne hn
  have h2 := n_ne hn
  rw [looMean, mean]
  field_simp
  ring

/-- **Leave-one-out cross-validation in closed form.** -/
theorem cv_eq (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (∑ i, (x i - looMean x i) ^ 2) / n =
      (n / (n - 1)) ^ 2 * ((∑ i, (x i - mean x) ^ 2) / n) := by
  simp only [sub_looMean hn, mul_pow, ← mul_sum, mul_div_assoc]

/-- **Jackknife pseudo-values** of the mean are the data. -/
theorem pseudo (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    n * mean x - (n - 1) * looMean x i = x i := by
  have h1 := n_sub_one_ne hn
  have h2 := n_ne hn
  rw [looMean, mean]
  field_simp
  ring

theorem looMean_sub_mean (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    looMean x i - mean x = -(x i - mean x) / (n - 1) := by
  have h1 := n_sub_one_ne hn
  have h2 := n_ne hn
  rw [looMean, mean]
  field_simp
  ring

theorem sum_sub_mean (hn : 2 ≤ n) (x : Fin n → ℝ) : ∑ i, (x i - mean x) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp [n_ne hn]
  ring

/-- The leave-one-out means average to the full mean. -/
theorem mean_looMean (hn : 2 ≤ n) (x : Fin n → ℝ) : (∑ i, looMean x i) / n = mean x := by
  have h : ∑ i, (looMean x i - mean x) = 0 := by
    simp only [looMean_sub_mean hn, neg_div, sum_neg_distrib, ← sum_div, sum_sub_mean hn,
      zero_div, neg_zero]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_eq_zero] at h
  rw [h]
  field_simp [n_ne hn]

/-- **Tukey's jackknife variance of the mean is `s² / n`.** -/
theorem jackknife_var (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (n - 1) / n * ∑ i, (looMean x i - mean x) ^ 2 =
      ((∑ i, (x i - mean x) ^ 2) / (n - 1)) / n := by
  have h1 := n_sub_one_ne hn
  have h2 := n_ne hn
  simp only [looMean_sub_mean hn, div_pow, neg_sq, ← sum_div]
  field_simp

/-! ### Least squares through the origin -/

/-- The least-squares slope through the origin. -/
noncomputable def slope (x y : Fin n → ℝ) : ℝ := (∑ j, x j * y j) / ∑ j, x j ^ 2

/-- The slope fitted without the `i`-th point. -/
noncomputable def looSlope (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, x j * y j - x i * y i) / (∑ j, x j ^ 2 - x i ^ 2)

/-- **The PRESS shortcut**: `yᵢ - β₋ᵢ xᵢ = (yᵢ - β xᵢ) / (1 - hᵢ)`, `hᵢ = xᵢ² / ∑ x²`. -/
theorem press (x y : Fin n → ℝ) (i : Fin n) (hS : ∑ j, x j ^ 2 ≠ 0)
    (hi : ∑ j, x j ^ 2 - x i ^ 2 ≠ 0) :
    y i - looSlope x y i * x i = (y i - slope x y * x i) / (1 - x i ^ 2 / ∑ j, x j ^ 2) := by
  have h3 : 1 - x i ^ 2 / ∑ j, x j ^ 2 ≠ 0 := by
    rw [one_sub_div hS]; exact div_ne_zero hi hS
  rw [eq_div_iff h3, looSlope, slope]
  field_simp
  ring

end LeaveOneOut
