/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Bernstein's inequality

* `two_mul_three_pow_le_factorial`: `2 · 3ⁿ ≤ (n + 2)!`;
* `exp_le_bernstein`: for `|t| < 3`, `e^t ≤ 1 + t + t² / (2 (1 - |t|/3))`, by comparing the
  exponential series with a geometric series;
* `mgf_le`: a centred variable with `|X| ≤ b` and variance `σ²` has
  `E e^{λX} ≤ exp (λ² σ² / (2 (1 - λb/3)))` for `0 ≤ λ < 3/b`;
* `bernstein` (**Bernstein's inequality**): for independent centred `X₁, …, Xₙ` with
  `|Xᵢ| ≤ b` and total variance `v = ∑ σᵢ²`, and `t > 0`,
  `P(∑ Xᵢ ≥ t) ≤ exp (-t² / (2 (v + b t / 3)))`.

Unlike Hoeffding's inequality, the exponent scales with the variance `v` rather than with
`n b²`: for rare events (`v ≪ n b²`) this is the sharp sub-Gaussian/sub-exponential tail
used for sample complexity bounds, matrix sparsification and decoder analysis.

The independent variables live on the product of finite probability spaces: coordinate `i`
has weights `p i : Ω → ℝ` and values `x i : Ω → ℝ`, and the sample `ω : Fin n → Ω` has
weight `∏ᵢ p i (ω i)`.

## References

* S. Bernstein, *Theory of Probability* (1927).
* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, Oxford (2013), §2.8.
-/

open Finset Real

namespace Bernstein

theorem two_mul_three_pow_le_factorial (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => simp [Nat.factorial]
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    have : 3 ≤ n + 1 + 2 := by omega
    nlinarith

/-- **Bernstein's bound on the exponential**. -/
theorem exp_le_bernstein {t : ℝ} (ht : |t| < 3) :
    exp t ≤ 1 + t + t ^ 2 / (2 * (1 - |t| / 3)) := by
  have hs : HasSum (fun n : ℕ => t ^ n / n.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  simp only [sum_range_succ, sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, zero_add, pow_one, Nat.factorial_one] at hs2
  have hr : |t| / 3 < 1 := by rw [div_lt_one (by norm_num)]; exact ht
  have hr0 : 0 ≤ |t| / 3 := by positivity
  have hg : HasSum (fun n : ℕ => t ^ 2 / 2 * (|t| / 3) ^ n) (t ^ 2 / 2 * (1 - |t| / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr).mul_left _
  have hle : ∀ n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ t ^ 2 / 2 * (|t| / 3) ^ n := by
    intro n
    have hf : (2 * 3 ^ n : ℝ) ≤ (n + 2).factorial := by
      exact_mod_cast two_mul_three_pow_le_factorial n
    have h1 : t ^ (n + 2) ≤ |t| ^ (n + 2) := by
      rw [← abs_pow]; exact le_abs_self _
    have hpos : (0 : ℝ) < 2 * 3 ^ n := by positivity
    calc t ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ |t| ^ (n + 2) / ((n + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ |t| ^ (n + 2) / (2 * 3 ^ n) := div_le_div_of_nonneg_left (by positivity) hpos hf
      _ = t ^ 2 / 2 * (|t| / 3) ^ n := by
          rw [pow_add, div_pow, ← sq_abs t]; field_simp
  have := hasSum_le hle hs2 hg
  have hne : 1 - |t| / 3 ≠ 0 := by linarith
  have e : t ^ 2 / 2 * (1 - |t| / 3)⁻¹ = t ^ 2 / (2 * (1 - |t| / 3)) := by
    field_simp
  linarith

variable {Ω : Type*} [Fintype Ω]

/-- **Bernstein's moment generating function bound** for a single centred variable. -/
theorem mgf_le {p x : Ω → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hmean : ∑ a, p a * x a = 0) {b : ℝ} (hb : ∀ a, |x a| ≤ b) {l : ℝ} (hl : 0 ≤ l)
    (hlb : l * b < 3) :
    ∑ a, p a * exp (l * x a) ≤ exp (l ^ 2 * (∑ a, p a * x a ^ 2) / (2 * (1 - l * b / 3))) := by
  have hden : 0 < 1 - l * b / 3 := by linarith
  have hpt : ∀ a, exp (l * x a) ≤ 1 + l * x a + l ^ 2 * x a ^ 2 / (2 * (1 - l * b / 3)) := by
    intro a
    have habs : |l * x a| ≤ l * b := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (hb a) hl
    have h1 := exp_le_bernstein (t := l * x a) (by linarith)
    have hd1 : 0 < 1 - |l * x a| / 3 := by linarith
    have h2 : (l * x a) ^ 2 / (2 * (1 - |l * x a| / 3)) ≤
        l ^ 2 * x a ^ 2 / (2 * (1 - l * b / 3)) := by
      rw [mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  calc ∑ a, p a * exp (l * x a)
      ≤ ∑ a, p a * (1 + l * x a + l ^ 2 * x a ^ 2 / (2 * (1 - l * b / 3))) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hp0 a)
    _ = ∑ a, p a + l * ∑ a, p a * x a +
          l ^ 2 * (∑ a, p a * x a ^ 2) / (2 * (1 - l * b / 3)) := by
        rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
    _ = 1 + l ^ 2 * (∑ a, p a * x a ^ 2) / (2 * (1 - l * b / 3)) := by
        rw [hp1, hmean, mul_zero, add_zero]
    _ ≤ _ := by
        rw [add_comm]; exact add_one_le_exp _

/-- **Bernstein's inequality** for independent bounded centred variables. -/
theorem bernstein {n : ℕ} {p x : Fin n → Ω → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (hmean : ∀ i, ∑ a, p i a * x i a = 0) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ i a, |x i a| ≤ b) {t : ℝ} (ht : 0 < t)
    (hv : 0 < ∑ i, ∑ a, p i a * x i a ^ 2) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)), ∏ i, p i (ω i) ≤
      exp (-t ^ 2 / (2 * (∑ i, ∑ a, p i a * x i a ^ 2 + b * t / 3))) := by
  set v := ∑ i, ∑ a, p i a * x i a ^ 2
  set D := v + b * t / 3
  have hD : 0 < D := by positivity
  set l := t / D
  have hl : 0 < l := div_pos ht hD
  have h3D : 3 * D = 3 * v + b * t := by simp only [D]; ring
  have hlb : l * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]; nlinarith
  have hden : 1 - l * b / 3 = v / D := by
    simp only [l]
    field_simp
    linarith
  have hw0 : ∀ ω : Fin n → Ω, 0 ≤ ∏ i, p i (ω i) := fun ω => prod_nonneg fun i _ => hp0 i _
  -- Markov / Chernoff step
  have hmarkov : ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)), ∏ i, p i (ω i) ≤
      exp (-(l * t)) * ∑ ω : Fin n → Ω, (∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i)) := by
    rw [mul_sum]
    calc _ ≤ ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)),
          exp (-(l * t)) * ((∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i))) := by
          refine sum_le_sum fun ω hω => ?_
          have hω' : t ≤ ∑ i, x i (ω i) := (mem_filter.mp hω).2
          have : 1 ≤ exp (-(l * t)) * exp (l * ∑ i, x i (ω i)) := by
            rw [← exp_add]; exact one_le_exp (by nlinarith)
          nlinarith [hw0 ω]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg (exp_pos _).le (mul_nonneg (hw0 ω) (exp_pos _).le)
  -- factorization of the moment generating function
  have hfac : ∑ ω : Fin n → Ω, (∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i)) =
      ∏ i, ∑ a, p i a * exp (l * x i a) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum, exp_sum, ← prod_mul_distrib]
  have hmgf : ∏ i, ∑ a, p i a * exp (l * x i a) ≤
      ∏ i, exp (l ^ 2 * (∑ a, p i a * x i a ^ 2) / (2 * (1 - l * b / 3))) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (hp0 i a) (exp_pos _).le)
      fun i _ => mgf_le (hp0 i) (hp1 i) (hmean i) (hb i) hl.le hlb
  rw [← exp_sum, ← sum_div, ← mul_sum] at hmgf
  calc _ ≤ exp (-(l * t)) * ∑ ω : Fin n → Ω, (∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i)) :=
        hmarkov
    _ ≤ exp (-(l * t)) * exp (l ^ 2 * v / (2 * (1 - l * b / 3))) := by
        rw [hfac]; exact mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ = exp (-t ^ 2 / (2 * D)) := by
        rw [← exp_add]
        congr 1
        rw [hden]
        simp only [l]
        field_simp
        ring

end Bernstein
