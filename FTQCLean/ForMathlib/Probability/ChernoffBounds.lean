/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.Bennett

/-!
# Multiplicative Chernoff bounds for Poisson trials

Let `S = ∑ᵢ Bᵢ` with independent Bernoulli variables `Bᵢ` of means `qᵢ ∈ [0, 1]`, and
`μ = ∑ᵢ qᵢ`. The `i`-th trial is the coordinate `ω i : Bool` with weight `q i` on `true`.

* `mgf_bernoulli_le`: `E e^{λBᵢ} = 1 + qᵢ (e^λ - 1) ≤ exp (qᵢ (e^λ - 1))`;
* `upper_tail` (**multiplicative Chernoff, upper tail**): for `δ > 0`,
  `P(S ≥ (1+δ)μ) ≤ exp (-μ ((1+δ) log (1+δ) - δ)) = (e^δ / (1+δ)^{1+δ})^μ`;
* `upper_tail_simple`: `P(S ≥ (1+δ)μ) ≤ exp (-δ² μ / (2 + δ))`, and for `δ ≤ 1`,
  `upper_tail_le_three`: `≤ exp (-δ² μ / 3)`;
* `exp_neg_le`: `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`;
* `lower_tail` (**lower tail**): for `δ ≥ 0`, `P(S ≤ (1-δ)μ) ≤ exp (-δ² μ / 2)`.

These are the bounds used to show that, below threshold, the number of faults in a large
circuit concentrates around its mean.

## References

* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum
  of observations*, Ann. Math. Statist. 23 (1952).
* M. Mitzenmacher, E. Upfal, *Probability and Computing*, §4.2.
-/

open Finset Real

namespace ChernoffBounds

/-- Weights of a Bernoulli trial. -/
def bern (q : ℝ) : Bool → ℝ := fun a => if a then q else 1 - q

/-- The indicator value. -/
def ind : Bool → ℝ := fun a => if a then 1 else 0

theorem bern_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a : Bool) : 0 ≤ bern q a := by
  cases a
  · simp only [bern, Bool.false_eq_true, ↓reduceIte]; linarith
  · simpa [bern] using h0

theorem sum_bern (q : ℝ) : ∑ a, bern q a = 1 := by
  simp [bern]

theorem mgf_bernoulli_le {q : ℝ} (l : ℝ) :
    ∑ a, bern q a * exp (l * ind a) ≤ exp (q * (exp l - 1)) := by
  have e : ∑ a, bern q a * exp (l * ind a) = q * (exp l - 1) + 1 := by
    simp [bern, ind]; ring
  rw [e]; exact add_one_le_exp _

variable {n : ℕ} {q : Fin n → ℝ}

theorem prod_mgf_le (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (l : ℝ) :
    ∏ i, ∑ a, bern (q i) a * exp (l * ind a) ≤ exp ((∑ i, q i) * (exp l - 1)) := by
  calc _ ≤ ∏ i, exp (q i * (exp l - 1)) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun a _ =>
          mul_nonneg (bern_nonneg (hq0 i) (hq1 i) a) (exp_pos _).le)
          fun i _ => mgf_bernoulli_le l
    _ = _ := by rw [← exp_sum, ← sum_mul]

/-- The probability that at least `t` trials succeed. -/
noncomputable def upperProb (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω : Fin n → Bool => t ≤ ∑ i, ind (ω i)), ∏ i, bern (q i) (ω i)

/-- The probability that at most `t` trials succeed. -/
noncomputable def lowerProb (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω : Fin n → Bool => ∑ i, ind (ω i) ≤ t), ∏ i, bern (q i) (ω i)

/-- **Multiplicative Chernoff bound, upper tail**. -/
theorem upper_tail (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    upperProb q ((1 + δ) * ∑ i, q i) ≤
      exp (-(∑ i, q i) * ((1 + δ) * log (1 + δ) - δ)) := by
  set μ := ∑ i, q i
  have hl : 0 ≤ log (1 + δ) := log_nonneg (by linarith)
  have h := Bennett.chernoff (p := fun i => bern (q i)) (x := fun _ => ind)
    (t := (1 + δ) * μ) (fun i a => bern_nonneg (hq0 i) (hq1 i) a) hl
  refine h.trans ?_
  calc _ ≤ exp (-(log (1 + δ) * ((1 + δ) * μ))) * exp (μ * (exp (log (1 + δ)) - 1)) :=
        mul_le_mul_of_nonneg_left (prod_mgf_le hq0 hq1 _) (exp_pos _).le
    _ = _ := by
        rw [← exp_add, exp_log (by linarith)]
        congr 1; ring

/-- `h(δ) = (1+δ) log (1+δ) - δ ≥ δ² / (2 + δ)`. -/
theorem bennett_h_ge {δ : ℝ} (hδ : 0 ≤ δ) : δ ^ 2 / (2 + δ) ≤ (1 + δ) * log (1 + δ) - δ := by
  have h := le_log_one_add_of_nonneg hδ
  have h2 : (1 + δ) * (2 * δ / (δ + 2)) ≤ (1 + δ) * log (1 + δ) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have e : (1 + δ) * (2 * δ / (δ + 2)) - δ = δ ^ 2 / (2 + δ) := by
    field_simp; ring
  linarith

theorem upper_tail_simple (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    upperProb q ((1 + δ) * ∑ i, q i) ≤ exp (-(δ ^ 2 * (∑ i, q i) / (2 + δ))) := by
  refine (upper_tail hq0 hq1 hδ).trans (exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => hq0 i
  have := mul_le_mul_of_nonneg_left (bennett_h_ge hδ.le) hμ
  have e : δ ^ 2 * (∑ i, q i) / (2 + δ) = (∑ i, q i) * (δ ^ 2 / (2 + δ)) := by ring
  rw [neg_mul, e]
  linarith

theorem upper_tail_le_three (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    upperProb q ((1 + δ) * ∑ i, q i) ≤ exp (-(δ ^ 2 * (∑ i, q i) / 3)) := by
  refine (upper_tail_simple hq0 hq1 hδ).trans (exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => hq0 i
  have : δ ^ 2 * (∑ i, q i) / 3 ≤ δ ^ 2 * (∑ i, q i) / (2 + δ) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h3 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
    have := sum_le_exp_of_nonneg hx 4
    simp only [sum_range_succ, sum_range_zero, pow_zero, Nat.factorial, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.succ_eq_add_one, Nat.cast_mul] at this
    norm_num at this
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  have hq : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  calc (1 : ℝ) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6) * (1 - x + x ^ 2 / 2) := by
        nlinarith [pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
    _ ≤ (1 - x + x ^ 2 / 2) * exp x := by
        rw [mul_comm (1 - x + x ^ 2 / 2)]; exact mul_le_mul_of_nonneg_right h3 hq

/-- **Multiplicative Chernoff bound, lower tail**. -/
theorem lower_tail (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    lowerProb q ((1 - δ) * ∑ i, q i) ≤ exp (-(δ ^ 2 * (∑ i, q i) / 2)) := by
  set μ := ∑ i, q i
  have hμ : 0 ≤ μ := sum_nonneg fun i _ => hq0 i
  have h := Bennett.chernoff (p := fun i => bern (q i)) (x := fun _ a => -ind a)
    (t := -((1 - δ) * μ)) (fun i a => bern_nonneg (hq0 i) (hq1 i) a) hδ
  have hfilt : (univ.filter fun ω : Fin n → Bool => ∑ i, ind (ω i) ≤ (1 - δ) * μ) =
      univ.filter fun ω : Fin n → Bool => -((1 - δ) * μ) ≤ ∑ i, -ind (ω i) := by
    ext ω; simp only [mem_filter, mem_univ, true_and, sum_neg_distrib, neg_le_neg_iff]
  rw [lowerProb, hfilt]
  refine h.trans ?_
  have hm : ∏ i, ∑ a, bern (q i) a * exp (δ * -ind a) ≤ exp (μ * (exp (-δ) - 1)) := by
    have := prod_mgf_le hq0 hq1 (-δ)
    simpa only [mul_neg, neg_mul] using this
  calc _ ≤ exp (-(δ * -((1 - δ) * μ))) * exp (μ * (exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = exp (δ * (1 - δ) * μ + μ * (exp (-δ) - 1)) := by rw [← exp_add]; ring_nf
    _ ≤ _ := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (exp_neg_le hδ) hμ
        change _ ≤ -(δ ^ 2 * μ / 2)
        nlinarith

end ChernoffBounds
