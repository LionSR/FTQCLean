/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.Bernstein
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bennett's inequality

* `exp_sub_le`: for `|x| ≤ b` (`b > 0`) and `λ ≥ 0`,
  `e^{λx} - 1 - λx ≤ (x²/b²) (e^{λb} - 1 - λb)`, termwise on the exponential series;
* `chernoff`: for independent coordinates, `P(∑ Xᵢ ≥ t) ≤ e^{-λt} ∏ᵢ E e^{λXᵢ}`;
* `bennett` (**Bennett's inequality**): for independent centred `|Xᵢ| ≤ b` with total
  variance `v > 0`, and `t > 0`,
  `P(∑ Xᵢ ≥ t) ≤ exp (-(v/b²) h(bt/v))`, `h(u) = (1 + u) log (1 + u) - u`.

Since `h(u) ≥ u² / (2(1 + u/3))`, Bennett implies Bernstein (`Bernstein.bernstein`); for
large deviations `u ≫ 1` it is sharper, with the Poisson-type tail `exp (-(t/b) log (bt/v))`.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*,
  J. Amer. Statist. Assoc. 57 (1962).
* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, §2.7.
-/

open Finset Real

namespace Bennett

/-- Termwise comparison of exponential series. -/
theorem exp_sub_le {x b l : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (hl : 0 ≤ l) :
    exp (l * x) - 1 - l * x ≤ x ^ 2 / b ^ 2 * (exp (l * b) - 1 - l * b) := by
  have hs : ∀ y : ℝ, HasSum (fun n : ℕ => y ^ (n + 2) / ((n + 2).factorial : ℝ))
      (exp y - 1 - y) := by
    intro y
    have h0 : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (exp y) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
    have h := (hasSum_nat_add_iff' 2).mpr h0
    simp only [sum_range_succ, sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.factorial_one] at h
    convert h using 1; ring
  have hle : ∀ n : ℕ, (l * x) ^ (n + 2) / ((n + 2).factorial : ℝ) ≤
      x ^ 2 / b ^ 2 * ((l * b) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
    intro n
    have hf : (0 : ℝ) < (n + 2).factorial := by positivity
    have hxn : x ^ (n + 2) ≤ x ^ 2 * b ^ n := by
      calc x ^ (n + 2) ≤ |x| ^ (n + 2) := by rw [← abs_pow]; exact le_abs_self _
        _ = x ^ 2 * |x| ^ n := by rw [pow_add, sq_abs, mul_comm]
        _ ≤ x ^ 2 * b ^ n := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg x) hx n) (sq_nonneg x)
    have e : x ^ 2 / b ^ 2 * ((l * b) ^ (n + 2) / ((n + 2).factorial : ℝ)) =
        l ^ (n + 2) * (x ^ 2 * b ^ n) / ((n + 2).factorial : ℝ) := by
      field_simp; ring
    rw [e, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxn (by positivity)) hf.le
  exact hasSum_le hle (hs (l * x)) ((hs (l * b)).mul_left _)

variable {Ω : Type*} [Fintype Ω]

/-- **The Chernoff bound** for independent coordinates. -/
theorem chernoff {n : ℕ} {p x : Fin n → Ω → ℝ} (hp0 : ∀ i a, 0 ≤ p i a) {t l : ℝ}
    (hl : 0 ≤ l) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)), ∏ i, p i (ω i) ≤
      exp (-(l * t)) * ∏ i, ∑ a, p i a * exp (l * x i a) := by
  have hw0 : ∀ ω : Fin n → Ω, 0 ≤ ∏ i, p i (ω i) := fun ω => prod_nonneg fun i _ => hp0 i _
  have hfac : ∑ ω : Fin n → Ω, (∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i)) =
      ∏ i, ∑ a, p i a * exp (l * x i a) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum, exp_sum, ← prod_mul_distrib]
  rw [← hfac, mul_sum]
  calc _ ≤ ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)),
        exp (-(l * t)) * ((∏ i, p i (ω i)) * exp (l * ∑ i, x i (ω i))) := by
        refine sum_le_sum fun ω hω => ?_
        have hω' : t ≤ ∑ i, x i (ω i) := (mem_filter.mp hω).2
        have : 1 ≤ exp (-(l * t)) * exp (l * ∑ i, x i (ω i)) := by
          rw [← exp_add]; exact one_le_exp (by nlinarith)
        nlinarith [hw0 ω]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
        mul_nonneg (exp_pos _).le (mul_nonneg (hw0 ω) (exp_pos _).le)

/-- Bennett's function. -/
noncomputable def h (u : ℝ) : ℝ := (1 + u) * log (1 + u) - u

/-- **Bennett's inequality**. -/
theorem bennett {n : ℕ} {p x : Fin n → Ω → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (hmean : ∀ i, ∑ a, p i a * x i a = 0) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ i a, |x i a| ≤ b) {t : ℝ} (ht : 0 < t)
    (hv : 0 < ∑ i, ∑ a, p i a * x i a ^ 2) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Ω => t ≤ ∑ i, x i (ω i)), ∏ i, p i (ω i) ≤
      exp (-((∑ i, ∑ a, p i a * x i a ^ 2) / b ^ 2 *
        h (b * t / ∑ i, ∑ a, p i a * x i a ^ 2))) := by
  set v := ∑ i, ∑ a, p i a * x i a ^ 2
  set u := b * t / v
  have hu : 0 < u := by positivity
  set l := log (1 + u) / b
  have hl : 0 ≤ l := div_nonneg (log_nonneg (by linarith)) hb0.le
  set K := exp (l * b) - 1 - l * b
  have hmgf : ∀ i, ∑ a, p i a * exp (l * x i a) ≤ exp ((∑ a, p i a * x i a ^ 2) / b ^ 2 * K) := by
    intro i
    calc ∑ a, p i a * exp (l * x i a)
        ≤ ∑ a, p i a * (1 + l * x i a + x i a ^ 2 / b ^ 2 * K) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (by linarith [exp_sub_le hb0 (hb i a) hl]) (hp0 i a)
      _ = ∑ a, p i a + l * ∑ a, p i a * x i a + (∑ a, p i a * x i a ^ 2) / b ^ 2 * K := by
          rw [mul_sum, sum_div, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
      _ = 1 + (∑ a, p i a * x i a ^ 2) / b ^ 2 * K := by rw [hp1, hmean, mul_zero, add_zero]
      _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _
  have hprod : ∏ i, ∑ a, p i a * exp (l * x i a) ≤ exp (v / b ^ 2 * K) := by
    calc _ ≤ ∏ i, exp ((∑ a, p i a * x i a ^ 2) / b ^ 2 * K) :=
          prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (hp0 i a) (exp_pos _).le)
            fun i _ => hmgf i
      _ = _ := by rw [← exp_sum, ← sum_mul, ← sum_div]
  have hlb : l * b = log (1 + u) := by simp only [l]; field_simp
  have hK : K = u - log (1 + u) := by
    simp only [K]; rw [hlb, exp_log (by linarith)]; ring
  calc _ ≤ exp (-(l * t)) * ∏ i, ∑ a, p i a * exp (l * x i a) := chernoff hp0 hl
    _ ≤ exp (-(l * t)) * exp (v / b ^ 2 * K) := mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = _ := by
        rw [← exp_add]
        congr 1
        rw [hK, h]
        have ht' : t = u * v / b := by simp only [u]; field_simp
        rw [ht']
        simp only [l]
        field_simp
        ring

end Bennett
