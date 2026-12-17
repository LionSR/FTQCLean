/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tails of the binomial expansion

Two bounds on the part of a binomial expansion with more than `t` factors `ε`, by its first
term up to a constant. They control the probability, and the size, of the part of an
independent noise channel on `n` sites that acts on more than `t` sites.

Source: Gottesman, Section 1.3.4, Lemma 1.2 (p. 19).

## Main statements

* `binomial_tail_le`: `∑_{j > t} C(n, j) ε^j (1 - ε)^(n - j) ≤ C(n, t + 1) ε^(t + 1)`.
* `binomial_tail_le_mul_add_pow`: the common estimate
  `∑_{j > t} C(n, j) x^j y^(n - j) ≤ C(n, t + 1) x^(t + 1) (x + y)^(n - t - 1)`.
* `binomial_tail_le_exp`: `∑_{j > t} C(n, j) ε^j ≤ C(n, t + 1) (e ε)^(t + 1)` when
  `ε (n - t - 1) ≤ t + 1`.
-/

open Finset

/-- For `t + 1 ≤ j`, choosing `j` elements of `n` is bounded by choosing `t + 1` of them and
then `j - (t + 1)` of the remaining `n - (t + 1)`. -/
theorem Nat.choose_le_choose_mul_choose {n t j : ℕ} (htj : t + 1 ≤ j) :
    n.choose j ≤ n.choose (t + 1) * (n - (t + 1)).choose (j - (t + 1)) := by
  rw [← Nat.choose_mul htj]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos htj)

/-- For `0 ≤ x` and `0 ≤ y`, the terms of degree more than `t` in `x` of the binomial
expansion of `(x + y)^n` sum to at most `C(n, t + 1) x^(t + 1) (x + y)^(n - t - 1)`. -/
theorem binomial_tail_le_mul_add_pow (n t : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ j ∈ Icc (t + 1) n, (n.choose j : ℝ) * x ^ j * y ^ (n - j) ≤
      (n.choose (t + 1) : ℝ) * x ^ (t + 1) * (x + y) ^ (n - (t + 1)) := by
  rcases le_or_gt n t with hn | hn
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = t + 1 + m := ⟨n - (t + 1), by omega⟩
  rw [show t + 1 + m - (t + 1) = m by omega, add_pow, mul_sum,
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show t + 1 + m + 1 - (t + 1) = m + 1 by omega]
  refine sum_le_sum fun i _ => ?_
  have hc := Nat.choose_le_choose_mul_choose (n := t + 1 + m) (j := t + 1 + i) (t := t)
    (by omega)
  rw [show t + 1 + m - (t + 1) = m by omega, show t + 1 + i - (t + 1) = i by omega] at hc
  have hc' : ((t + 1 + m).choose (t + 1 + i) : ℝ) ≤
      (t + 1 + m).choose (t + 1) * m.choose i := by
    exact_mod_cast hc
  rw [show t + 1 + m - (t + 1 + i) = m - i by omega, pow_add]
  calc ((t + 1 + m).choose (t + 1 + i) : ℝ) * (x ^ (t + 1) * x ^ i) * y ^ (m - i)
      ≤ ((t + 1 + m).choose (t + 1) * m.choose i) * (x ^ (t + 1) * x ^ i) * y ^ (m - i) := by
        gcongr
    _ = _ := by ring

/-- **Tail of the binomial distribution** (Gottesman, Lemma 1.2 (a), p. 19): for
`0 ≤ ε ≤ 1` the probability of more than `t` successes among `n` independent trials of
probability `ε` is at most `C(n, t + 1) ε^(t + 1)`.

**Book ambiguity:** the lemma is stated for `0 < t < n`; the bound holds for all `t` and
`n`, the sum being empty when `n ≤ t`. -/
theorem binomial_tail_le (n t : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∑ j ∈ Icc (t + 1) n, (n.choose j : ℝ) * ε ^ j * (1 - ε) ^ (n - j) ≤
      (n.choose (t + 1) : ℝ) * ε ^ (t + 1) := by
  simpa using binomial_tail_le_mul_add_pow n t h0 (sub_nonneg.2 h1)

/-- **Tail of the binomial expansion** (Gottesman, Lemma 1.2 (b), p. 19): if `0 ≤ ε` and
`ε (n - t - 1) ≤ t + 1`, then `∑_{j > t} C(n, j) ε^j ≤ C(n, t + 1) (e ε)^(t + 1)`.

**Book erratum:** the printed proof bounds `(1 + ε)^(n - t - 1)` through an inequality
written in the wrong direction; the statement is correct and follows from
`1 + ε ≤ exp ε`. The hypothesis is written here without the quotient
`(t + 1) / (n - t - 1)`, which has no meaning for `n = t + 1`. -/
theorem binomial_tail_le_exp (n t : ℕ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ε * ((n : ℝ) - t - 1) ≤ t + 1) :
    ∑ j ∈ Icc (t + 1) n, (n.choose j : ℝ) * ε ^ j ≤
      (n.choose (t + 1) : ℝ) * (Real.exp 1 * ε) ^ (t + 1) := by
  rcases le_or_gt n t with hn | hn
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  have key := binomial_tail_le_mul_add_pow n t h0 zero_le_one
  simp only [one_pow, mul_one] at key
  refine key.trans ?_
  have hcast : ((n - (t + 1) : ℕ) : ℝ) = (n : ℝ) - t - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpow : (ε + 1) ^ (n - (t + 1)) ≤ Real.exp 1 ^ (t + 1) := by
    calc (ε + 1) ^ (n - (t + 1)) ≤ Real.exp ε ^ (n - (t + 1)) := by
          gcongr; exact Real.add_one_le_exp ε
      _ = Real.exp (ε * ((n : ℝ) - t - 1)) := by
          rw [← Real.exp_natCast_mul, hcast, mul_comm]
      _ ≤ Real.exp (t + 1) := Real.exp_le_exp.2 h
      _ = Real.exp 1 ^ (t + 1) := by
          rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [mul_pow, mul_assoc, mul_comm (Real.exp 1 ^ (t + 1))]
  gcongr
