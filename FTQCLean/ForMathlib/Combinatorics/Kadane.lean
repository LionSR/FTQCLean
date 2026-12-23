/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Kadane's maximum-subarray algorithm

For a sequence `a : ℕ → ℤ` write `S i j = ∑_{i ≤ t < j} a t` (so `S i i = 0` is the empty
subarray). Kadane's algorithm scans once, maintaining

* `cur (k + 1) = max 0 (cur k + a k)`, the best sum of a subarray *ending* at `k`, and
* `best (k + 1) = max (best k) (cur (k + 1))`, the best sum of a subarray of `a 0, …, a k`.

* `Kadane.le_cur`, `Kadane.exists_cur`: `cur k = max_{i ≤ k} S i k`;
* `Kadane.le_best`, `Kadane.exists_best`: `best k = max_{i ≤ j ≤ k} S i j`.

The minimum subarray sum is obtained by running the scan on `-a`.

## References

* J. Bentley, *Programming Pearls: algorithm design techniques*, CACM 27 (1984).
-/

open Finset

namespace Kadane

variable (a : ℕ → ℤ)

/-- Subarray sum `a i + ⋯ + a (j - 1)`. -/
def S (i j : ℕ) : ℤ := ∑ t ∈ Ico i j, a t

/-- Best sum of a (possibly empty) subarray ending just before `k`. -/
def cur : ℕ → ℤ
  | 0 => 0
  | k + 1 => max 0 (cur k + a k)

/-- Best sum of a (possibly empty) subarray of `a 0, …, a (k - 1)`. -/
def best : ℕ → ℤ
  | 0 => 0
  | k + 1 => max (best k) (cur a (k + 1))

theorem S_self (i : ℕ) : S a i i = 0 := by simp [S]

theorem S_succ {i k : ℕ} (h : i ≤ k) : S a i (k + 1) = S a i k + a k := by
  simp [S, sum_Ico_succ_top h]

theorem le_cur : ∀ {k i : ℕ}, i ≤ k → S a i k ≤ cur a k
  | 0, i, h => by rw [Nat.le_zero.1 h, S_self]; rfl
  | k + 1, i, h => by
    rcases h.lt_or_eq with h | rfl
    · rw [S_succ a (Nat.lt_succ_iff.1 h), cur]
      exact le_max_of_le_right (by linarith [le_cur (Nat.lt_succ_iff.1 h)])
    · rw [S_self, cur]; exact le_max_left _ _

theorem exists_cur : ∀ k, ∃ i ≤ k, cur a k = S a i k
  | 0 => ⟨0, le_rfl, by simp [cur, S]⟩
  | k + 1 => by
    rcases le_total (cur a k + a k) 0 with h | h
    · exact ⟨k + 1, le_rfl, by rw [cur, max_eq_left h, S_self]⟩
    · obtain ⟨i, hi, he⟩ := exists_cur k
      exact ⟨i, hi.trans k.le_succ, by rw [cur, max_eq_right h, S_succ a hi, he]⟩

/-- `cur k` is the maximum sum of a subarray ending just before `k`. -/
theorem cur_isGreatest (k : ℕ) : IsGreatest {s | ∃ i ≤ k, s = S a i k} (cur a k) :=
  let ⟨i, hi, he⟩ := exists_cur a k
  ⟨⟨i, hi, he⟩, by rintro _ ⟨j, hj, rfl⟩; exact le_cur a hj⟩

theorem le_best : ∀ {k i j : ℕ}, i ≤ j → j ≤ k → S a i j ≤ best a k
  | 0, i, j, hij, hj => by
    rw [Nat.le_zero.1 hj, Nat.le_zero.1 (hij.trans hj), S_self]; rfl
  | k + 1, i, j, hij, hj => by
    rw [best]
    rcases hj.lt_or_eq with hj | rfl
    · exact le_max_of_le_left (le_best hij (Nat.lt_succ_iff.1 hj))
    · exact le_max_of_le_right (le_cur a hij)

theorem exists_best : ∀ k, ∃ i j, i ≤ j ∧ j ≤ k ∧ best a k = S a i j
  | 0 => ⟨0, 0, le_rfl, le_rfl, by simp [best, S]⟩
  | k + 1 => by
    rcases le_total (best a k) (cur a (k + 1)) with h | h
    · obtain ⟨i, hi, he⟩ := exists_cur a (k + 1)
      exact ⟨i, k + 1, hi, le_rfl, by rw [best, max_eq_right h, he]⟩
    · obtain ⟨i, j, hij, hj, he⟩ := exists_best k
      exact ⟨i, j, hij, hj.trans k.le_succ, by rw [best, max_eq_left h, he]⟩

/-- **Kadane's theorem**: `best k` is the maximum subarray sum of `a 0, …, a (k - 1)`. -/
theorem best_isGreatest (k : ℕ) :
    IsGreatest {s | ∃ i j, i ≤ j ∧ j ≤ k ∧ s = S a i j} (best a k) :=
  let ⟨i, j, hij, hj, he⟩ := exists_best a k
  ⟨⟨i, j, hij, hj, he⟩, by rintro _ ⟨i', j', h1, h2, rfl⟩; exact le_best a h1 h2⟩

/-- Example: the classic instance `[-2, 1, -3, 4, -1, 2, 1, -5, 4]` has maximum `6`. -/
example : best (fun t => [-2, 1, -3, 4, -1, 2, 1, -5, 4].getD t 0) 9 = 6 := by decide

end Kadane
