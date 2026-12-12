/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BellStirling
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Fubini numbers and Touchard polynomials

* `succ_mul_stirlingSecond` : `(k+1) S(n, k+1) = ∑_{j<n} C(n, j) S(j, k)`.
* `fubini n = ∑ₖ k! S(n, k)`, the number of ordered set partitions (weak orders) of an `n`-set,
  and its recurrence `fubini_succ` : `F(n+1) = ∑_{j ≤ n} C(n+1, j) F(j)`.
* `touchard n = ∑ₖ S(n, k) Xᵏ`, with `touchard_succ` : `Tₙ₊₁ = X ∑ⱼ C(n, j) Tⱼ` and
  `touchard_eval_one` : `Tₙ(1) = Bₙ`.
-/

open Finset Polynomial

namespace Fubini

/-- `(k+1) S(n, k+1) = ∑_{j<n} C(n, j) S(j, k)`. -/
theorem succ_mul_stirlingSecond (n k : ℕ) :
    (k + 1) * Nat.stirlingSecond n (k + 1) =
      ∑ j ∈ range n, n.choose j * Nat.stirlingSecond j k := by
  have h1 := Nat.stirlingSecond_succ_succ n k
  have h2 := BellStirling.stirlingSecond_succ_succ_eq_sum n k
  rw [BellStirling.T, sum_range_succ, Nat.choose_self, one_mul] at h2
  omega

/-- The Fubini (ordered Bell) numbers. -/
def fubini (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), k.factorial * Nat.stirlingSecond n k

@[simp] theorem fubini_zero : fubini 0 = 1 := by simp [fubini]

/-- Sums of `k! S(j, k)` may be taken over any range covering `0, …, j`. -/
theorem fubini_eq_sum {j m : ℕ} (h : j ≤ m) :
    fubini j = ∑ k ∈ range (m + 1), k.factorial * Nat.stirlingSecond j k := by
  rw [fubini]
  refine sum_subset (range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  rw [mem_range] at hk hk'
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), mul_zero]

/-- **Recurrence**: `F(n+1) = ∑_{j ≤ n} C(n+1, j) F(j)`. -/
theorem fubini_succ (n : ℕ) :
    fubini (n + 1) = ∑ j ∈ range (n + 1), (n + 1).choose j * fubini j := by
  rw [fubini, sum_range_succ', Nat.stirlingSecond_succ_zero, mul_zero, add_zero]
  have : ∀ k ∈ range (n + 1), (k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ range (n + 1), (n + 1).choose j * (k.factorial * Nat.stirlingSecond j k) := by
    intro k _
    rw [Nat.factorial_succ, mul_comm (k + 1), mul_assoc, succ_mul_stirlingSecond, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, fubini_eq_sum (by have := mem_range.mp hj; omega : j ≤ n)]

theorem fubini_one : fubini 1 = 1 := by
  rw [fubini_succ]; simp

theorem fubini_two : fubini 2 = 3 := by
  rw [fubini_succ, sum_range_succ, fubini_one]; simp

theorem fubini_three : fubini 3 = 13 := by
  rw [fubini_succ, sum_range_succ, sum_range_succ, fubini_two, fubini_one]; simp

/-- The Touchard (exponential) polynomials `Tₙ(x) = ∑ₖ S(n, k) xᵏ`. -/
noncomputable def touchard (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R[X]) * X ^ k

variable {R : Type*} [CommSemiring R]

theorem touchard_eq_sum {j m : ℕ} (h : j ≤ m) :
    touchard R j = ∑ k ∈ range (m + 1), (Nat.stirlingSecond j k : R[X]) * X ^ k := by
  rw [touchard]
  refine sum_subset (range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  rw [mem_range] at hk hk'
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- **Recurrence**: `Tₙ₊₁(x) = x ∑_{j ≤ n} C(n, j) Tⱼ(x)`. -/
theorem touchard_succ (n : ℕ) :
    touchard R (n + 1) = X * ∑ j ∈ range (n + 1), (n.choose j : R[X]) * touchard R j := by
  rw [touchard, sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  have : ∀ k ∈ range (n + 1), (Nat.stirlingSecond (n + 1) (k + 1) : R[X]) * X ^ (k + 1) =
      X * ∑ j ∈ range (n + 1), (n.choose j : R[X]) * ((Nat.stirlingSecond j k : R[X]) * X ^ k) := by
    intro k _
    rw [BellStirling.stirlingSecond_succ_succ_eq_sum, BellStirling.T, Nat.cast_sum, sum_mul,
      mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [sum_congr rfl this, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, touchard_eq_sum (by have := mem_range.mp hj; omega : j ≤ n)]

/-- `Tₙ(1) = Bₙ`. -/
theorem touchard_eval_one (n : ℕ) : (touchard R n).eval 1 = (Nat.bell n : R) := by
  rw [touchard, eval_finsetSum, BellStirling.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  simp

end Fubini
