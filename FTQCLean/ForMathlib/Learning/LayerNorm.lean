/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Layer normalisation

For a vector `x` indexed by a nonempty finite set of size `n`, with mean `μ(x)` and variance
`v(x) = (1/n) ∑ (xᵢ - μ)²`, layer normalisation with stabiliser `ε ≥ 0` is
`LN_ε(x)ᵢ = (xᵢ - μ(x)) / √(v(x) + ε)`.

* `sum_ln`: the output is centred, `∑ LN_ε(x)ᵢ = 0`;
* `sum_sq_ln`: `∑ LN_ε(x)ᵢ² = n v / (v + ε)`, hence `= n` when `ε = 0` and `v > 0`
  (`sum_sq_ln_zero`), and `≤ n` always (`sum_sq_ln_le`): the output lies on (or inside) the
  sphere of radius `√n` in the hyperplane `∑ yᵢ = 0`;
* `ln_shift`: invariance under adding a constant, `LN(x + c) = LN(x)`;
* `ln_scale`: for `ε = 0`, invariance under positive rescaling, `LN(a x) = LN(x)` for `a > 0`.

## References

* J. L. Ba, J. R. Kiros and G. E. Hinton, *Layer normalization*, arXiv:1607.06450 (2016).
-/

open Finset

namespace LayerNorm

variable {ι : Type*} [Fintype ι]

/-- The mean. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- The (biased) variance. -/
noncomputable def var (x : ι → ℝ) : ℝ := (∑ i, (x i - mean x) ^ 2) / Fintype.card ι

/-- Layer normalisation. -/
noncomputable def ln (ε : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => (x i - mean x) / Real.sqrt (var x + ε)

theorem var_nonneg (x : ι → ℝ) : 0 ≤ var x :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem sum_sub_mean [Nonempty ι] (x : ι → ℝ) : ∑ i, (x i - mean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean]
  field_simp
  ring

theorem sum_ln [Nonempty ι] (ε : ℝ) (x : ι → ℝ) : ∑ i, ln ε x i = 0 := by
  simp only [ln, ← sum_div, sum_sub_mean, zero_div]

theorem sum_sq_ln [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) :
    ∑ i, ln ε x i ^ 2 = Fintype.card ι * var x / (var x + ε) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hve : 0 ≤ var x + ε := add_nonneg (var_nonneg x) hε
  simp only [ln, div_pow, Real.sq_sqrt hve, ← sum_div]
  congr 1
  rw [var]
  field_simp

theorem sum_sq_ln_zero [Nonempty ι] (x : ι → ℝ) (hv : 0 < var x) :
    ∑ i, ln 0 x i ^ 2 = Fintype.card ι := by
  rw [sum_sq_ln le_rfl, add_zero, mul_div_assoc, div_self hv.ne', mul_one]

theorem sum_sq_ln_le [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) :
    ∑ i, ln ε x i ^ 2 ≤ Fintype.card ι := by
  rw [sum_sq_ln hε]
  rcases (add_nonneg (var_nonneg x) hε).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hpos]
    have := var_nonneg x
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith

theorem mean_shift (x : ι → ℝ) (c : ℝ) [Nonempty ι] :
    mean (fun i => x i + c) = mean x + c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem ln_shift [Nonempty ι] (ε : ℝ) (x : ι → ℝ) (c : ℝ) :
    ln ε (fun i => x i + c) = ln ε x := by
  have h : ∀ i, x i + c - mean (fun i => x i + c) = x i - mean x := by
    intro i; rw [mean_shift]; ring
  funext i
  simp only [ln, var, h]

theorem ln_scale [Nonempty ι] (x : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    ln 0 (fun i => a * x i) = ln 0 x := by
  have hmean : mean (fun i => a * x i) = a * mean x := by
    simp only [mean, ← mul_sum, mul_div_assoc]
  have h : ∀ i, a * x i - mean (fun i => a * x i) = a * (x i - mean x) := by
    intro i; rw [hmean]; ring
  have hvar : var (fun i => a * x i) = a ^ 2 * var x := by
    simp only [var, h, mul_pow, ← mul_sum, mul_div_assoc]
  funext i
  simp only [ln, h, hvar, add_zero]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rcases (var_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero, div_zero, div_zero]
  · have : 0 < Real.sqrt (var x) := Real.sqrt_pos.2 hpos
    field_simp

end LayerNorm
