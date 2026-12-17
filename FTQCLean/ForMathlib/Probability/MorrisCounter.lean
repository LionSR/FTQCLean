/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Morris approximate counter

Morris' counter stores `X`, starting at `0`, and on each increment sets `X ← X + 1` with
probability `2^{-X}`; it returns `2^X - 1`. The register needs only `O(log log n)` bits.

`MorrisCounter.p n x` is the exact distribution of `X` after `n` increments.

* `MorrisCounter.expect_succ`: one-step recursion for expectations;
* `MorrisCounter.sum_p`: `p n` is a probability distribution supported on `{0, …, n}`;
* `MorrisCounter.expect_two_pow`: **unbiasedness**, `E[2^X] = n + 1`;
* `MorrisCounter.expect_four_pow`: `E[4^X] = 1 + 3 n (n + 1) / 2`;
* `MorrisCounter.variance`: `Var(2^X - 1) = n (n - 1) / 2`;
* `MorrisCounter.chebyshev`: `P(|2^X - 1 - n| ≥ ε n) ≤ 1 / (2 ε²)`.

## References

* R. Morris, *Counting large numbers of events in small registers*, CACM 21 (1978).
* P. Flajolet, *Approximate counting: a detailed analysis*, BIT 25 (1985).
-/

open Finset

namespace MorrisCounter

/-- Distribution of the register after `n` increments. -/
noncomputable def p : ℕ → ℕ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, 0 => p n 0 * (1 - (1 / 2) ^ 0)
  | n + 1, x + 1 => p n (x + 1) * (1 - (1 / 2) ^ (x + 1)) + p n x * (1 / 2) ^ x

/-- Expectation after `n` increments. -/
noncomputable def E (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ x ∈ range (n + 1), p n x * f x

theorem p_eq_zero : ∀ n x, n < x → p n x = 0
  | 0, x, h => by simp [p, Nat.pos_iff_ne_zero.mp h]
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x + 1, h => by
    simp only [p, p_eq_zero n (x + 1) (by omega), p_eq_zero n x (by omega), zero_mul, add_zero]

theorem p_nonneg : ∀ n x, 0 ≤ p n x
  | 0, x => by unfold p; split_ifs <;> norm_num
  | n + 1, 0 => by simp [p]
  | n + 1, x + 1 => by
    simp only [p]
    have h1 : (1 / 2 : ℝ) ^ (x + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := p_nonneg n (x + 1)
    have := p_nonneg n x
    positivity

/-- **One-step recursion**: one increment acts on test functions by
`f ↦ (1 - 2^{-x}) f(x) + 2^{-x} f(x + 1)`. -/
theorem expect_succ (n : ℕ) (f : ℕ → ℝ) :
    E (n + 1) f = E n fun x => (1 - (1 / 2) ^ x) * f x + (1 / 2) ^ x * f (x + 1) := by
  simp only [E]
  rw [sum_range_succ']
  simp only [p, pow_zero, sub_self, mul_zero, zero_mul, add_zero, add_mul, sum_add_distrib]
  rw [sum_range_succ' (fun x => p n x * ((1 - (1 / 2) ^ x) * f x + (1 / 2) ^ x * f (x + 1))),
    sum_range_succ (fun x => p n (x + 1) * (1 - (1 / 2) ^ (x + 1)) * f (x + 1)),
    p_eq_zero n (n + 1) (Nat.lt_succ_self n)]
  simp only [pow_zero, sub_self, zero_mul, mul_add, sum_add_distrib, one_mul, zero_add, add_zero]
  have e1 : ∀ x, p n (x + 1) * (1 - (1 / 2) ^ (x + 1)) * f (x + 1) =
      p n (x + 1) * ((1 - (1 / 2) ^ (x + 1)) * f (x + 1)) := fun x => by ring
  have e2 : ∀ x, p n x * (1 / 2) ^ x * f (x + 1) = p n x * ((1 / 2) ^ x * f (x + 1)) :=
    fun x => by ring
  simp only [e1, e2]
  rw [sum_range_succ' (fun x => p n x * ((1 / 2) ^ x * f (x + 1)))]
  simp only [pow_zero, one_mul]
  ring

theorem expect_add (n : ℕ) (f g : ℕ → ℝ) : E n (fun x => f x + g x) = E n f + E n g := by
  simp only [E, mul_add, sum_add_distrib]

theorem expect_smul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : E n (fun x => c * f x) = c * E n f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem expect_const (n : ℕ) (c : ℝ) : E n (fun _ => c) = c := by
  induction n with
  | zero => simp [E, p]
  | succ n ih => rw [expect_succ]; simp only [← add_mul, sub_add_cancel, one_mul, ih]

/-- `p n` is a probability distribution. -/
theorem sum_p (n : ℕ) : ∑ x ∈ range (n + 1), p n x = 1 := by
  simpa [E] using expect_const n 1

/-- **Unbiasedness**: `E[2^X] = n + 1`. -/
theorem expect_two_pow (n : ℕ) : E n (fun x => 2 ^ x) = n + 1 := by
  induction n with
  | zero => simp [E, p]
  | succ n ih =>
    rw [expect_succ]
    have : ∀ x : ℕ, (1 - (1 / 2 : ℝ) ^ x) * 2 ^ x + (1 / 2) ^ x * 2 ^ (x + 1) = 2 ^ x + 1 :=
      fun x => by rw [one_div, inv_pow, pow_succ]; field_simp; ring
    simp only [this, expect_add, ih, expect_const]
    push_cast; ring

/-- `E[4^X] = 1 + 3 n (n + 1) / 2`. -/
theorem expect_four_pow (n : ℕ) : E n (fun x => 4 ^ x) = 1 + 3 * n * (n + 1) / 2 := by
  induction n with
  | zero => simp [E, p]
  | succ n ih =>
    rw [expect_succ]
    have : ∀ x : ℕ, (1 - (1 / 2 : ℝ) ^ x) * 4 ^ x + (1 / 2) ^ x * 4 ^ (x + 1) =
        4 ^ x + 3 * 2 ^ x := fun x => by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, one_div, inv_pow]
      field_simp; ring
    simp only [this, expect_add, ih, expect_smul, expect_two_pow]
    push_cast; ring

/-- **Variance**: `E[(2^X - 1 - n)²] = n (n - 1) / 2`. -/
theorem variance (n : ℕ) : E n (fun x => (2 ^ x - 1 - n) ^ 2) = n * (n - 1) / 2 := by
  have : ∀ x : ℕ, ((2 : ℝ) ^ x - 1 - n) ^ 2 =
      4 ^ x + (-(2 * (n + 1))) * 2 ^ x + (n + 1) ^ 2 := fun x => by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 x, pow_mul]; ring
  simp only [this, expect_add, expect_smul, expect_four_pow, expect_two_pow, expect_const]
  ring

/-- **Chebyshev bound** for the Morris estimate. -/
theorem chebyshev (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    ∑ x ∈ (range (n + 1)).filter (fun x => ε * n ≤ |(2 : ℝ) ^ x - 1 - n|), p n x ≤
      1 / (2 * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (ε * n) ^ 2 := by positivity
  have key : (ε * n) ^ 2 * ∑ x ∈ (range (n + 1)).filter
      (fun x => ε * n ≤ |(2 : ℝ) ^ x - 1 - n|), p n x ≤ n * (n - 1) / 2 := by
    rw [← variance, E, mul_sum]
    calc ∑ x ∈ (range (n + 1)).filter (fun x => ε * n ≤ |(2 : ℝ) ^ x - 1 - n|),
          (ε * n) ^ 2 * p n x
        ≤ ∑ x ∈ (range (n + 1)).filter (fun x => ε * n ≤ |(2 : ℝ) ^ x - 1 - n|),
          p n x * ((2 : ℝ) ^ x - 1 - n) ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          have h := (mem_filter.mp hx).2
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (p_nonneg n x)
          rw [← sq_abs ((2 : ℝ) ^ x - 1 - n)]
          exact pow_le_pow_left₀ (by positivity) h 2
      _ ≤ ∑ x ∈ range (n + 1), p n x * ((2 : ℝ) ^ x - 1 - n) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            mul_nonneg (p_nonneg n x) (sq_nonneg _)
  rw [← le_div_iff₀' hd] at key
  refine key.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ε, sq_nonneg (n : ℝ), mul_pos (pow_pos hε 2) hn']

end MorrisCounter
