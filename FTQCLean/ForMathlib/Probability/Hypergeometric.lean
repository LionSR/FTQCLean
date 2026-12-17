/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Moments of the hypergeometric distribution

Draw `n` balls without replacement from an urn with `K` white and `M` black balls,
`N = K + M`. The number `X` of white balls drawn has
`P(X = i) = C(K, i) C(M, j) / C(N, n)` for `i + j = n`.

* `Hypergeometric.sum_pmf` (**Vandermonde**): the weights `C(K, i) C(M, j)` sum to `C(N, n)`.
* `Hypergeometric.mean_nat`: `N ∑ i C(K, i) C(M, j) = n K C(N, n)`; so
  `Hypergeometric.mean`: `𝔼 X = n K / N`.
* `Hypergeometric.fact_nat`: `N (N - 1) ∑ i (i - 1) C(K, i) C(M, j) = n (n - 1) K (K - 1) C(N, n)`;
  so `Hypergeometric.fact`: `𝔼 X(X - 1) = n (n - 1) K (K - 1) / (N (N - 1))`.
* `Hypergeometric.var` : `Var X = n (K/N) (1 - K/N) (N - n)/(N - 1)`: the binomial variance
  times the **finite population correction** `(N - n)/(N - 1)`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, §II.6, §IX.
-/

open Finset Finset.Nat

namespace Hypergeometric

/-- **Vandermonde.** -/
theorem sum_pmf (K M n : ℕ) :
    ∑ p ∈ antidiagonal n, K.choose p.1 * M.choose p.2 = (K + M).choose n :=
  (Nat.add_choose_eq K M n).symm

/-- The shifted first moment. -/
theorem sum_mul_succ (K M n : ℕ) :
    ∑ p ∈ antidiagonal (n + 1), p.1 * ((K + 1).choose p.1 * M.choose p.2) =
      (K + 1) * (K + M).choose n := by
  rw [sum_antidiagonal_succ, zero_mul, zero_add, Nat.add_choose_eq, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have := Nat.add_one_mul_choose_eq K p.1
  push_cast
  rw [← mul_assoc, mul_comm (p.1 + 1), ← this]
  ring

/-- The shifted second factorial moment. -/
theorem sum_fact_succ (K M n : ℕ) :
    ∑ p ∈ antidiagonal (n + 2), p.1 * (p.1 - 1) * ((K + 2).choose p.1 * M.choose p.2) =
      (K + 2) * (K + 1) * (K + M).choose n := by
  rw [sum_antidiagonal_succ, sum_antidiagonal_succ]
  simp only [zero_mul, zero_add, Nat.add_sub_cancel, Nat.sub_self, mul_zero]
  rw [Nat.add_choose_eq K M n, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h1 := Nat.add_one_mul_choose_eq (K + 1) (p.1 + 1)
  have h2 := Nat.add_one_mul_choose_eq K p.1
  calc (p.1 + 1 + 1) * (p.1 + 1) * ((K + 2).choose (p.1 + 1 + 1) * M.choose p.2)
      = ((K + 1 + 1).choose (p.1 + 1 + 1) * (p.1 + 1 + 1)) * (p.1 + 1) * M.choose p.2 := by ring
    _ = (K + 2) * ((K + 1).choose (p.1 + 1) * (p.1 + 1)) * M.choose p.2 := by rw [← h1]; ring
    _ = (K + 2) * (K + 1) * (K.choose p.1 * M.choose p.2) := by rw [← h2]; ring

/-- **The mean**, over `ℕ`. -/
theorem mean_nat (K M n : ℕ) :
    (K + M) * ∑ p ∈ antidiagonal n, p.1 * (K.choose p.1 * M.choose p.2) =
      n * K * (K + M).choose n := by
  rcases n with _ | n
  · simp
  rcases K with _ | K
  · simp only [zero_add, mul_zero, zero_mul]
    rw [sum_eq_zero]
    · simp
    intro p _
    rcases p with ⟨_ | i, j⟩ <;> simp
  rw [sum_mul_succ]
  have := Nat.add_one_mul_choose_eq (K + M) n
  rw [show K + 1 + M = K + M + 1 by ring]
  calc (K + M + 1) * ((K + 1) * (K + M).choose n)
      = (K + 1) * ((K + M + 1) * (K + M).choose n) := by ring
    _ = _ := by rw [this]; ring

/-- **The second factorial moment**, over `ℕ`. -/
theorem fact_nat (K M n : ℕ) :
    (K + M) * (K + M - 1) * ∑ p ∈ antidiagonal n, p.1 * (p.1 - 1) * (K.choose p.1 * M.choose p.2) =
      n * (n - 1) * (K * (K - 1)) * (K + M).choose n := by
  have hz : ∀ p : ℕ × ℕ, p.1 ≤ 1 → p.1 * (p.1 - 1) = 0 := by
    intro p hp; interval_cases h : p.1 <;> rfl
  rcases n with _ | _ | n
  · simp
  · rw [sum_eq_zero fun p hp => by
      rw [hz p (by rw [mem_antidiagonal] at hp; omega), zero_mul]]
    simp
  rcases K with _ | _ | K
  · rw [sum_eq_zero fun p _ => ?_]
    · simp
    rcases p with ⟨_ | i, j⟩ <;> simp
  · rw [sum_eq_zero fun p _ => ?_]
    · simp
    rcases p with ⟨_ | _ | i, j⟩
    · simp
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 1 + 1)]
  rw [sum_fact_succ]
  have h1 := Nat.add_one_mul_choose_eq (K + M + 1) (n + 1)
  have h2 := Nat.add_one_mul_choose_eq (K + M) n
  rw [show K + 1 + 1 + M = K + M + 1 + 1 by ring, show K + M + 1 + 1 - 1 = K + M + 1 by omega,
    show n + 1 + 1 - 1 = n + 1 by omega, show K + 1 + 1 - 1 = K + 1 by omega]
  calc (K + M + 1 + 1) * (K + M + 1) * ((K + 2) * (K + 1) * (K + M).choose n)
      = (K + 2) * (K + 1) * ((K + M + 1 + 1) * ((K + M + 1) * (K + M).choose n)) := by ring
    _ = (K + 2) * (K + 1) * ((K + M + 1 + 1) * (K + M + 1).choose (n + 1)) * (n + 1) := by
        rw [h2]; ring
    _ = _ := by rw [h1]; ring

/-- The normalized weights. -/
noncomputable def pmf (K M n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (K.choose p.1 * M.choose p.2 : ℝ) / (K + M).choose n

theorem sum_pmf_eq_one {K M n : ℕ} (hn : n ≤ K + M) : ∑ p ∈ antidiagonal n, pmf K M n p = 1 := by
  have hpos : (0 : ℝ) < (K + M).choose n := by exact_mod_cast Nat.choose_pos hn
  simp only [pmf]
  rw [← sum_div, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast sum_pmf K M n

/-- **The mean** `𝔼 X = n K / N`. -/
theorem mean {K M n : ℕ} (hn : n ≤ K + M) (hN : 0 < K + M) :
    ∑ p ∈ antidiagonal n, (p.1 : ℝ) * pmf K M n p = n * K / (K + M) := by
  have hpos : (0 : ℝ) < (K + M).choose n := by exact_mod_cast Nat.choose_pos hn
  have hN' : (0 : ℝ) < K + M := by exact_mod_cast hN
  have h : ((K + M : ℕ) : ℝ) * ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (K.choose p.1 * M.choose p.2) =
      n * K * (K + M).choose n := by exact_mod_cast mean_nat K M n
  simp only [pmf, mul_div_assoc', ← sum_div]
  push_cast at h
  rw [div_eq_div_iff hpos.ne' hN'.ne']
  linear_combination h

/-- **The second factorial moment** `𝔼 X(X-1) = n(n-1)K(K-1)/(N(N-1))`. -/
theorem fact {K M n : ℕ} (hn : n ≤ K + M) (hN : 2 ≤ K + M) :
    ∑ p ∈ antidiagonal n, ((p.1 : ℝ) * (p.1 - 1)) * pmf K M n p =
      n * (n - 1) * (K * (K - 1)) / ((K + M) * (K + M - 1)) := by
  have hpos : (0 : ℝ) < (K + M).choose n := by exact_mod_cast Nat.choose_pos hn
  have hN' : (1 : ℝ) < K + M := by exact_mod_cast hN
  have h := fact_nat K M n
  have cast_sub : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * (m - 1) := by
    intro m; rcases m with _ | m <;> simp
  have h' : ((K + M : ℝ) * (K + M - 1)) * ∑ p ∈ antidiagonal n,
      (p.1 : ℝ) * (p.1 - 1) * (K.choose p.1 * M.choose p.2) =
      n * (n - 1) * (K * (K - 1)) * (K + M).choose n := by
    have := congrArg (fun m : ℕ => (m : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    rw [show ((K + M - 1 : ℕ) : ℝ) = (K + M : ℝ) - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
    simp only [Nat.cast_add] at this
    convert this using 2
    · refine sum_congr rfl fun p _ => ?_
      rw [← cast_sub]; push_cast; ring
    · rw [← cast_sub n, ← cast_sub K]; push_cast; ring
  simp only [pmf, mul_div_assoc', ← sum_div]
  have hd : (0 : ℝ) < (K + M) * (K + M - 1) := by nlinarith
  rw [div_eq_div_iff hpos.ne' hd.ne']
  linear_combination h'

/-- **The variance**, with the finite population correction. -/
theorem var {K M n : ℕ} (hn : n ≤ K + M) (hN : 2 ≤ K + M) :
    ∑ p ∈ antidiagonal n, ((p.1 : ℝ) - n * K / (K + M)) ^ 2 * pmf K M n p =
      n * (K / (K + M)) * (1 - K / (K + M)) * ((K + M) - n) / ((K + M) - 1) := by
  have hN' : (1 : ℝ) < K + M := by exact_mod_cast hN
  have e : ∀ p : ℕ × ℕ, ((p.1 : ℝ) - n * K / (K + M)) ^ 2 * pmf K M n p =
      ((p.1 : ℝ) * (p.1 - 1)) * pmf K M n p + (1 - 2 * (n * K / (K + M))) *
        ((p.1 : ℝ) * pmf K M n p) + (n * K / (K + M)) ^ 2 * pmf K M n p := by
    intro p; ring
  rw [sum_congr rfl fun p _ => e p, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    fact hn hN, mean hn (by omega), sum_pmf_eq_one hn]
  have h1 : (K + M : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (K + M : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end Hypergeometric
