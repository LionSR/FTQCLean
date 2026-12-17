/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Eulerian numbers and Worpitzky's identity

The Eulerian number `A(n, k)` counts the permutations of `n` letters with `k` descents. Here it
is defined by its recurrence
`A(n+1, k) = (k + 1) A(n, k) + (n + 1 - k) A(n, k - 1)`, `A(0, k) = [k = 0]`.

## Main results

* `EulerianNumbers.worpitzky` (**Worpitzky 1883**): `x ^ n = ∑_{k ≤ n} A(n, k) (x + k choose n)`.
  The induction step rests on
  `x (x + k choose n) = (n - k) (x + k + 1 choose n + 1) + (k + 1) (x + k choose n + 1)`.
* `EulerianNumbers.sum_eulerian`: `∑_k A(n, k) = n!`.
* `EulerianNumbers.eulerian_one`: `A(n, 1) + n + 1 = 2 ^ n`.
* `EulerianNumbers.eulerian_eq_zero`: `A(n, k) = 0` for `k ≥ max n 1`.

## References

* J. Worpitzky, *Studien über die Bernoullischen und Eulerschen Zahlen*, J. reine angew. Math.
  94 (1883), 203–232.
-/

open Finset

namespace EulerianNumbers

/-- The Eulerian numbers, by their recurrence. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

@[simp] lemma eulerian_zero_zero : eulerian 0 0 = 1 := rfl

@[simp] lemma eulerian_zero_succ (k : ℕ) : eulerian 0 (k + 1) = 0 := rfl

lemma eulerian_succ_succ (n k : ℕ) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := rfl

@[simp] lemma eulerian_zero_right (n : ℕ) : eulerian n 0 = 1 := by
  cases n <;> rfl

/-- `A(n, k) = 0` for `k ≥ n` and `k ≥ 1`. -/
theorem eulerian_eq_zero {n k : ℕ} (hnk : n ≤ k) (hk : 1 ≤ k) : eulerian n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [eulerian_succ_succ, ih (by omega) (by omega), Nat.sub_eq_zero_of_le (by omega)]
    simp

@[simp] lemma eulerian_self_succ (n : ℕ) : eulerian n (n + 1) = 0 :=
  eulerian_eq_zero (by omega) (by omega)

/-- `A(n, 1) = 2 ^ n - n - 1`. -/
theorem eulerian_one (n : ℕ) : eulerian n 1 + n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerian_succ_succ, eulerian_zero_right, pow_succ, ← ih]
    ring_nf
    omega

/-- **Row sums.** `∑_k A(n, k) = n!`. -/
theorem sum_eulerian (n : ℕ) : ∑ k ∈ range (n + 1), eulerian n k = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ', eulerian_zero_right]
    simp only [eulerian_succ_succ, sum_add_distrib]
    have h1 : ∑ k ∈ range (n + 1), (k + 2) * eulerian n (k + 1) + 1 =
        ∑ k ∈ range (n + 1), (k + 1) * eulerian n k := by
      rw [sum_range_succ, eulerian_self_succ, mul_zero, add_zero]
      rw [sum_range_succ' (fun k => (k + 1) * eulerian n k), eulerian_zero_right]
    rw [add_right_comm, h1, ← sum_add_distrib, Nat.factorial_succ, ← ih, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [← add_mul]
    congr 1
    omega

/-- The binomial identity behind Worpitzky's identity:
`x (x + k choose n) = (n - k) (x + k + 1 choose n + 1) + (k + 1) (x + k choose n + 1)`. -/
theorem mul_choose (x n k : ℕ) (hk : k ≤ n) :
    x * (x + k).choose n =
      (n - k) * (x + k + 1).choose (n + 1) + (k + 1) * (x + k).choose (n + 1) := by
  rw [Nat.choose_succ_succ', mul_add, add_assoc, ← add_mul,
    show n - k + (k + 1) = n + 1 by omega, mul_comm (n + 1), Nat.choose_succ_right_eq]
  rcases Nat.lt_or_ge (x + k) n with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · rw [mul_comm (n - k), ← mul_add, mul_comm]
    congr 1
    omega

/-- **Worpitzky's identity.** `x ^ n = ∑_{k ≤ n} A(n, k) (x + k choose n)`. -/
theorem worpitzky (x n : ℕ) :
    x ^ n = ∑ k ∈ range (n + 1), eulerian n k * (x + k).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, sum_mul]
    have hstep : ∀ k ∈ range (n + 1), eulerian n k * (x + k).choose n * x =
        (n - k) * eulerian n k * (x + k + 1).choose (n + 1) +
          (k + 1) * eulerian n k * (x + k).choose (n + 1) := by
      intro k hk
      rw [mul_assoc, mul_comm _ x, mul_choose x n k (by have := mem_range.1 hk; omega)]
      ring
    rw [sum_congr rfl hstep, sum_add_distrib]
    have h1 : ∑ k ∈ range (n + 1), (k + 1) * eulerian n k * (x + k).choose (n + 1) =
        ∑ k ∈ range (n + 1), (k + 2) * eulerian n (k + 1) * (x + (k + 1)).choose (n + 1) +
          1 * (x + 0).choose (n + 1) := by
      rw [sum_range_succ (fun k => (k + 2) * eulerian n (k + 1) * _), eulerian_self_succ]
      rw [sum_range_succ', eulerian_zero_right]
      simp
    have h2 : ∀ k ∈ range (n + 1), (n - k) * eulerian n k * (x + k + 1).choose (n + 1) =
        (n - k) * eulerian n k * (x + (k + 1)).choose (n + 1) := fun k _ => by
      rw [add_assoc]
    have hR : ∑ k ∈ range (n + 1 + 1), eulerian (n + 1) k * (x + k).choose (n + 1) =
        ∑ k ∈ range (n + 1), (n - k) * eulerian n k * (x + (k + 1)).choose (n + 1) +
          (∑ k ∈ range (n + 1), (k + 2) * eulerian n (k + 1) * (x + (k + 1)).choose (n + 1) +
            1 * (x + 0).choose (n + 1)) := by
      rw [sum_range_succ', eulerian_zero_right]
      simp only [eulerian_succ_succ, add_mul, sum_add_distrib]
      ring
    rw [hR, ← h1, sum_congr rfl h2]

end EulerianNumbers
