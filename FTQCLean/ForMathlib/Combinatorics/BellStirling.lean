/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Bell numbers are row sums of Stirling numbers of the second kind

## Main results

* `BellStirling.stirlingSecond_succ_succ_eq_sum`: `S(n+1, k+1) = ∑ⱼ C(n, j) S(j, k)` (the block
  containing the last element has `n - j` further elements). Proved from the defining recurrence.
* `BellStirling.bell_eq_sum_stirlingSecond`: `Bₙ = ∑ₖ S(n, k)`, linking Mathlib's `Nat.bell`
  (defined by `B_{n+1} = ∑ᵢ C(n, i) B_{n-i}`) with `Nat.stirlingSecond`.
-/

open Finset

namespace BellStirling

/-- `T(n, k) = ∑_{j ≤ n} C(n, j) S(j, k)`. -/
def T (n k : ℕ) : ℕ := ∑ j ∈ range (n + 1), n.choose j * Nat.stirlingSecond j k

/-- Pascal's rule for `T`. -/
lemma T_succ (n k : ℕ) :
    T (n + 1) k = ∑ j ∈ range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) k + T n k := by
  rw [T, sum_range_succ', Nat.choose_zero_right]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [T, sum_range_succ' (fun j => n.choose j * Nat.stirlingSecond j k), sum_range_succ,
    Nat.choose_succ_self, zero_mul, add_zero, Nat.choose_zero_right]

/-- **`S(n+1, k+1) = ∑ⱼ C(n, j) S(j, k)`.** -/
theorem stirlingSecond_succ_succ_eq_sum (n k : ℕ) : Nat.stirlingSecond (n + 1) (k + 1) = T n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [T, Nat.stirlingSecond_succ_succ]
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, ih, T_succ]
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [ih k]
      have h : ∑ j ∈ range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) (k + 1) =
          (k + 1) * T n (k + 1) + T n k := by
        rw [T, T, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.stirlingSecond_succ_succ]
        ring
      rw [h]
      ring

/-- **Bell numbers are row sums of Stirling numbers.** `Bₙ = ∑_{k ≤ n} S(n, k)`. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ range (n + 1), Nat.stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    rw [← sum_range_reflect]
    have h1 : ∀ i ∈ range (n + 1), n.choose (n + 1 - 1 - i) * (n - (n + 1 - 1 - i)).bell =
        ∑ k ∈ range (n + 1), n.choose i * Nat.stirlingSecond i k := by
      intro i hi
      have hi' := mem_range.1 hi
      rw [show n + 1 - 1 - i = n - i by omega, Nat.choose_symm (by omega),
        show n - (n - i) = i by omega, ih i (by omega), mul_sum]
      refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
      rw [Nat.stirlingSecond_eq_zero_of_lt (by simp at hk; omega), mul_zero]
    rw [sum_congr rfl h1, sum_comm, sum_range_succ' (fun k => Nat.stirlingSecond (n + 1) k),
      Nat.stirlingSecond_succ_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [stirlingSecond_succ_succ_eq_sum, T]

end BellStirling
