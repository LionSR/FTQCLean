/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Batch normalization

For a batch `x : ι → ℝ` with mean `μ` and (biased) variance `v = (1/n) ∑ (xᵢ - μ)²`, batch
normalization with stabilizer `ε ≥ 0` outputs `BN(x)ᵢ = (xᵢ - μ) / √(v + ε)`.

* `BatchNorm.sum_bn`: the normalized batch has mean `0`.
* `BatchNorm.var_bn`: its variance is `v / (v + ε)`; in particular it is `1` when `ε = 0` and the
  batch is not constant (`BatchNorm.var_bn_zero`), and `< 1` when `ε > 0`.
* `BatchNorm.bn_affine` (**invariance**): for `ε = 0`, `BN(a x + b) = BN(x)` for every `a > 0`
  and every `b`; this is why the bias of the preceding layer is redundant and why the layer is
  insensitive to the scale of its input weights.
* `BatchNorm.bn_neg_scale`: a negative scale flips the sign.

## References

* S. Ioffe, C. Szegedy, *Batch normalization: accelerating deep network training by reducing
  internal covariate shift*, ICML (2015).
-/

open Finset Real

namespace BatchNorm

variable {ι : Type*} [Fintype ι]

/-- The batch mean. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- The batch variance. -/
noncomputable def var (x : ι → ℝ) : ℝ := (∑ i, (x i - mean x) ^ 2) / Fintype.card ι

/-- Batch normalization. -/
noncomputable def bn (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ := (x i - mean x) / √(var x + ε)

theorem var_nonneg (x : ι → ℝ) : 0 ≤ var x :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem sum_sub_mean [Nonempty ι] (x : ι → ℝ) : ∑ i, (x i - mean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean]
  field_simp
  ring

/-- **The normalized batch has mean zero.** -/
theorem sum_bn [Nonempty ι] (ε : ℝ) (x : ι → ℝ) : ∑ i, bn ε x i = 0 := by
  simp only [bn, ← sum_div, sum_sub_mean, zero_div]

/-- **The normalized batch has variance `v / (v + ε)`.** -/
theorem var_bn [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) :
    (∑ i, bn ε x i ^ 2) / Fintype.card ι = var x / (var x + ε) := by
  have hv : 0 ≤ var x + ε := add_nonneg (var_nonneg x) hε
  simp only [bn, div_pow, sq_sqrt hv, ← sum_div]
  rw [div_div, mul_comm, ← div_div, ← var]

theorem var_bn_zero [Nonempty ι] (x : ι → ℝ) (hv : var x ≠ 0) :
    (∑ i, bn 0 x i ^ 2) / Fintype.card ι = 1 := by
  rw [var_bn le_rfl, add_zero, div_self hv]

theorem var_bn_lt_one [Nonempty ι] {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    (∑ i, bn ε x i ^ 2) / Fintype.card ι < 1 := by
  rw [var_bn hε.le, div_lt_one (by linarith [var_nonneg x])]
  linarith

theorem mean_affine [Nonempty ι] (a b : ℝ) (x : ι → ℝ) :
    mean (fun i => a * x i + b) = a * mean x + b := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [mean, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem var_affine [Nonempty ι] (a b : ℝ) (x : ι → ℝ) :
    var (fun i => a * x i + b) = a ^ 2 * var x := by
  simp only [var, mean_affine]
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- **Batch normalization is invariant under positive affine maps** of its input. -/
theorem bn_affine [Nonempty ι] {a : ℝ} (ha : 0 < a) (b : ℝ) (x : ι → ℝ) :
    bn 0 (fun i => a * x i + b) = bn 0 x := by
  funext i
  simp only [bn, add_zero, mean_affine, var_affine, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have : a * x i + b - (a * mean x + b) = a * (x i - mean x) := by ring
  rw [this, mul_div_mul_left _ _ ha.ne']

/-- A negative scale flips the sign. -/
theorem bn_neg_scale [Nonempty ι] {a : ℝ} (ha : a < 0) (b : ℝ) (x : ι → ℝ) :
    bn 0 (fun i => a * x i + b) = fun i => -bn 0 x i := by
  funext i
  simp only [bn, add_zero, mean_affine, var_affine, sqrt_mul (sq_nonneg a), sqrt_sq_eq_abs,
    abs_of_neg ha]
  have : a * x i + b - (a * mean x + b) = -a * (-(x i - mean x)) := by ring
  rw [this, mul_div_mul_left _ _ (neg_ne_zero.2 ha.ne), neg_div]

end BatchNorm
