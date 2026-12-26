/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The characteristic function of a linear combination of independent Gaussian variables

* `integral_cexp_sum_mul_I`: **for independent variables, standard Gaussian at the coordinates
  with `a i ≠ 0`, `E exp(i ∑ a_i x_i) = exp(-∑ a_i² / 2)`.** The other coordinates may have any
  probability law.
-/

open MeasureTheory ProbabilityTheory Complex Finset

namespace GaussianCharFun

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **The characteristic function of a linear combination of independent Gaussian variables.** -/
theorem integral_cexp_sum_mul_I (a : ι → ℝ) (h : ∀ i, a i ≠ 0 → ν i = gaussianReal 0 1) :
    ∫ x, cexp (((∑ i, a i * x i : ℝ) : ℂ) * I) ∂(Measure.pi ν) =
      cexp (-((∑ i, a i ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : ∀ x : ι → ℝ, cexp (((∑ i, a i * x i : ℝ) : ℂ) * I) =
      ∏ i, cexp ((a i : ℂ) * (x i : ℂ) * I) := fun x => by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => cexp ((a i : ℂ) * (y : ℂ) * I))]
  have h2 : ∀ i, ∫ y, cexp ((a i : ℂ) * (y : ℂ) * I) ∂(ν i) = cexp (-((a i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · rw [h i hi, ← charFun_apply_real, charFun_gaussianReal]
      congr 1
      push_cast
      ring
  simp only [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

end GaussianCharFun
