/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Gaussian conjugate prior

Write `φ_v(z) = exp(-z² / 2v) / √(2π v)` for the centred normal density of variance `v > 0`.
A mean `μ ~ N(m, b)` observed through `x | μ ~ N(μ, a)` has joint density
`φ_a(x - μ) φ_b(μ - m)`.

* `GaussianConjugate.joint_eq` (**conjugacy**): the joint density factors as
  `φ_{a+b}(x - m) · φ_{ab/(a+b)}(μ - m')` with `m' = (b x + a m)/(a + b)`: the marginal of `x`
  is `N(m, a + b)` and the posterior of `μ` given `x` is `N(m', ab/(a+b))`.
* `GaussianConjugate.post_mean_eq`: the posterior mean is the precision-weighted average
  `m' = (x/a + m/b) / (1/a + 1/b)`, i.e. the prior mean shrunk towards the observation with
  gain `b/(a+b)` (`GaussianConjugate.post_mean_shrink`); `GaussianConjugate.post_prec`: the
  precisions add, `1/v' = 1/a + 1/b`, so the posterior is tighter than both the prior and the
  likelihood (`GaussianConjugate.post_var_lt`).

## References

* H. Raiffa, R. Schlaifer, *Applied Statistical Decision Theory*, Harvard (1961).
* A. Gelman et al., *Bayesian Data Analysis*, 3rd ed., CRC (2013), §2.5.
-/

open Real

namespace GaussianConjugate

/-- The centred normal density of variance `v`. -/
noncomputable def φ (v z : ℝ) : ℝ := exp (-z ^ 2 / (2 * v)) / √(2 * π * v)

/-- The posterior mean. -/
noncomputable def postMean (a b x m : ℝ) : ℝ := (b * x + a * m) / (a + b)

/-- The posterior variance. -/
noncomputable def postVar (a b : ℝ) : ℝ := a * b / (a + b)

/-- **Conjugacy of the normal prior.** -/
theorem joint_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x μ m : ℝ) :
    φ a (x - μ) * φ b (μ - m) = φ (a + b) (x - m) * φ (postVar a b) (μ - postMean a b x m) := by
  have hab : 0 < a + b := by linarith
  have hv : 0 < postVar a b := div_pos (mul_pos ha hb) hab
  simp only [φ, postVar, postMean]
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add]
  congr 1
  · congr 1
    field_simp
    ring
  · rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp

/-- **The posterior mean is a precision-weighted average.** -/
theorem post_mean_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x m : ℝ) :
    postMean a b x m = (x / a + m / b) / (1 / a + 1 / b) := by
  have : 0 < a + b := by linarith
  rw [postMean]
  field_simp
  ring

/-- **Shrinkage**: `m' = m + b/(a+b) · (x - m)`. -/
theorem post_mean_shrink {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x m : ℝ) :
    postMean a b x m = m + b / (a + b) * (x - m) := by
  have : 0 < a + b := by linarith
  rw [postMean]
  field_simp
  ring

/-- **Precisions add.** -/
theorem post_prec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / postVar a b = 1 / a + 1 / b := by
  have : 0 < a + b := by linarith
  rw [postVar]
  field_simp
  ring

theorem post_var_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    postVar a b < a ∧ postVar a b < b := by
  have hab : 0 < a + b := by linarith
  rw [postVar, div_lt_iff₀ hab, div_lt_iff₀ hab]
  constructor <;> nlinarith

end GaussianConjugate
