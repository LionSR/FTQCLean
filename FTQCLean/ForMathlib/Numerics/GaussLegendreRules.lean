/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two- and three-point Gauss–Legendre rules

* `gauss2_exact`: `∫_{-1}^{1} p = p(-1/√3) + p(1/√3)` for every polynomial of degree `≤ 3`;
* `gauss2_not_exact`: the rule fails for `x⁴` (`2/5 ≠ 2/9`), so degree `3 = 2·2 - 1` is sharp;
* `gauss3_exact`: `∫_{-1}^{1} p = (5 p(-√(3/5)) + 8 p(0) + 5 p(√(3/5)))/9` for every
  polynomial of degree `≤ 5`;
* `gauss3_not_exact`: the rule fails for `x⁶` (`2/7 ≠ 6/25`), so degree `5 = 2·3 - 1` is sharp.

The nodes are the roots of the Legendre polynomials `P₂ = (3x² - 1)/2` and
`P₃ = (5x³ - 3x)/2`; `GaussQuadrature` proves exactness of degree `2n - 1` abstractly.

## References

* C. F. Gauss, *Methodus nova integralium valores per approximationem inveniendi*, Comment. Soc.
  Reg. Sci. Gotting. 3 (1816).
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press
  (1984), §2.7.
-/

open Polynomial intervalIntegral Finset

namespace GaussLegendreRules

lemma integral_monomial (i : ℕ) : ∫ x in (-1 : ℝ)..1, x ^ i = (1 - (-1) ^ (i + 1)) / (i + 1) := by
  rw [integral_pow]; simp

/-- Reduce exactness on polynomials of degree `< m` to monomials. -/
lemma exact_of_monomials {m : ℕ} (Q : (ℝ → ℝ) → ℝ)
    (hQ : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ), Q (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, Q (g i))
    (hQs : ∀ (a : ℝ) (g : ℝ → ℝ), Q (fun x => a * g x) = a * Q g)
    (hmon : ∀ i < m, Q (fun x => x ^ i) = ∫ x in (-1 : ℝ)..1, x ^ i)
    {p : ℝ[X]} (hp : p.natDegree < m) :
    Q (fun x => p.eval x) = ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hsum : ∀ x, p.eval x = ∑ i ∈ range m, p.coeff i * x ^ i := fun x => by
    conv_lhs => rw [p.as_sum_range' m hp]
    simp [eval_finsetSum]
  simp only [hsum]
  rw [hQ, intervalIntegral.integral_finsetSum fun i _ => by
    exact (continuous_const.mul (continuous_pow i)).intervalIntegrable _ _]
  refine sum_congr rfl fun i hi => ?_
  rw [hQs, intervalIntegral.integral_const_mul, hmon i (mem_range.1 hi)]

/-- The two-point Gauss–Legendre rule. -/
noncomputable def gauss2 (f : ℝ → ℝ) : ℝ := f (-(1 / √3)) + f (1 / √3)

/-- The three-point Gauss–Legendre rule. -/
noncomputable def gauss3 (f : ℝ → ℝ) : ℝ :=
  (5 * f (-√(3 / 5)) + 8 * f 0 + 5 * f (√(3 / 5))) / 9

lemma sq_inv_sqrt3 : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sq_sqrt35 : (√(3 / 5) : ℝ) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)

/-- **Two-point Gauss–Legendre** is exact for cubics. -/
theorem gauss2_exact {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    gauss2 (fun x => p.eval x) = ∫ x in (-1 : ℝ)..1, p.eval x := by
  refine exact_of_monomials gauss2 (fun s g => ?_) (fun a g => ?_) (fun i hi => ?_)
    (Nat.lt_succ_of_le hp)
  · simp only [gauss2, ← sum_add_distrib]
  · simp only [gauss2]; ring
  · rw [integral_monomial]
    have h := sq_inv_sqrt3
    simp only [gauss2]
    generalize 1 / √3 = a at h ⊢
    interval_cases i <;> push_cast
    · norm_num
    · ring
    · linear_combination 2 * h
    · ring

/-- The two-point rule is not exact for `x⁴`. -/
theorem gauss2_not_exact : gauss2 (fun x => x ^ 4) ≠ ∫ x in (-1 : ℝ)..1, x ^ 4 := by
  rw [integral_monomial]
  have h := sq_inv_sqrt3
  simp only [gauss2]
  generalize 1 / √3 = a at h ⊢
  have h4 : (-a) ^ 4 + a ^ 4 = 2 / 9 := by linear_combination (2 * a ^ 2 + 2 / 3) * h
  rw [h4]
  norm_num

/-- **Three-point Gauss–Legendre** is exact for quintics. -/
theorem gauss3_exact {p : ℝ[X]} (hp : p.natDegree ≤ 5) :
    gauss3 (fun x => p.eval x) = ∫ x in (-1 : ℝ)..1, p.eval x := by
  refine exact_of_monomials gauss3 (fun s g => ?_) (fun a g => ?_) (fun i hi => ?_)
    (Nat.lt_succ_of_le hp)
  · simp only [gauss3, mul_sum, ← sum_add_distrib, sum_div]
  · simp only [gauss3]; ring
  · rw [integral_monomial]
    have h := sq_sqrt35
    simp only [gauss3]
    generalize √(3 / 5) = b at h ⊢
    interval_cases i <;> push_cast
    · norm_num
    · ring
    · linear_combination (10 / 9) * h
    · ring
    · linear_combination (10 / 9) * (b ^ 2 + 3 / 5) * h
    · ring

/-- The three-point rule is not exact for `x⁶`. -/
theorem gauss3_not_exact : gauss3 (fun x => x ^ 6) ≠ ∫ x in (-1 : ℝ)..1, x ^ 6 := by
  rw [integral_monomial]
  have h := sq_sqrt35
  simp only [gauss3]
  generalize √(3 / 5) = b at h ⊢
  have h6 : (5 * (-b) ^ 6 + 8 * 0 ^ 6 + 5 * b ^ 6) / 9 = 6 / 25 := by
    linear_combination (10 / 9) * (b ^ 4 + 3 / 5 * b ^ 2 + 9 / 25) * h
  rw [h6]
  norm_num

end GaussLegendreRules
