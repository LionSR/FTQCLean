/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lah numbers

The (unsigned) Lah numbers `L(n, k)` are the change-of-basis coefficients from rising to falling
factorials:
`x^(n rising) = ∑_k L(n,k) x^(k falling)`.
They count partitions of an `n`-set into `k` nonempty linearly ordered blocks.

We define them by the recurrence `L(n+1, k+1) = (n + k + 1) L(n, k+1) + L(n, k)` and prove

* `ascPochhammer_eq_sum` : `ascPochhammer R n = ∑_{k ≤ n} L(n,k) · descPochhammer R k`;
* `lah_succ_succ_mul_factorial` : the closed form `L(n+1,k+1) (k+1)! = C(n,k) (n+1)!`;
* `lah_self`, `lah_one`, `lah_eq_zero_of_lt`.
-/

namespace FTQCLean.Lah

open Polynomial Finset

/-- The unsigned Lah numbers. -/
def lah : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (n + k + 1) * lah n (k + 1) + lah n k

@[simp] theorem lah_zero_zero : lah 0 0 = 1 := rfl

@[simp] theorem lah_zero_succ (k : ℕ) : lah 0 (k + 1) = 0 := rfl

@[simp] theorem lah_succ_zero (n : ℕ) : lah (n + 1) 0 = 0 := rfl

theorem lah_succ_succ (n k : ℕ) :
    lah (n + 1) (k + 1) = (n + k + 1) * lah n (k + 1) + lah n k := rfl

theorem lah_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → lah n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [lah_succ_succ, lah_eq_zero_of_lt (by omega : n < k + 1),
      lah_eq_zero_of_lt (by omega : n < k)]
    simp

@[simp] theorem lah_self : ∀ n : ℕ, lah n n = 1
  | 0 => rfl
  | n + 1 => by rw [lah_succ_succ, lah_eq_zero_of_lt (by omega : n < n + 1), lah_self n]; simp

theorem mul_lah_zero (n : ℕ) : n * lah n 0 = 0 := by
  cases n <;> simp

theorem lah_one : ∀ n : ℕ, lah (n + 1) 1 = (n + 1).factorial
  | 0 => rfl
  | n + 1 => by
    rw [lah_succ_succ, lah_one n, lah_succ_zero, Nat.factorial_succ (n + 1)]
    ring

theorem X_mul_descPochhammer {R : Type*} [CommRing R] (k : ℕ) :
    descPochhammer R k * X = descPochhammer R (k + 1) + (k : R[X]) * descPochhammer R k := by
  rw [descPochhammer_succ_right]
  ring

/-- **Rising factorials in the falling-factorial basis**: the Lah expansion. -/
theorem ascPochhammer_eq_sum {R : Type*} [CommRing R] (n : ℕ) :
    ascPochhammer R n = ∑ k ∈ range (n + 1), (lah n k : R[X]) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, sum_mul]
    have hL : ∀ k ∈ range (n + 1), (lah n k : R[X]) * descPochhammer R k * (X + (n : R[X])) =
        (lah n k : R[X]) * descPochhammer R (k + 1) +
          ((n + k : ℕ) : R[X]) * (lah n k : R[X]) * descPochhammer R k := by
      intro k _
      have := X_mul_descPochhammer (R := R) k
      push_cast
      linear_combination (lah n k : R[X]) * this
    have hS : ∑ k ∈ range (n + 1), ((n + k : ℕ) : R[X]) * (lah n k : R[X]) * descPochhammer R k =
        ∑ k ∈ range (n + 1),
          ((n + k + 1 : ℕ) : R[X]) * (lah n (k + 1) : R[X]) * descPochhammer R (k + 1) := by
      rw [sum_range_succ', sum_range_succ, lah_eq_zero_of_lt (by omega : n < n + 1)]
      have h0 : ((n + 0 : ℕ) : R[X]) * (lah n 0 : R[X]) = 0 := by
        rw [← Nat.cast_mul, Nat.add_zero, mul_lah_zero, Nat.cast_zero]
      rw [h0, zero_mul, add_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [show n + (k + 1) = n + k + 1 by omega]
    rw [sum_congr rfl hL, sum_add_distrib, hS, sum_range_succ' _ (n + 1)]
    simp only [lah_succ_zero, Nat.cast_zero, zero_mul, add_zero, lah_succ_succ, Nat.cast_add,
      Nat.cast_mul, add_mul, sum_add_distrib]
    rw [add_comm]

/-- **Closed form**: `L(n+1, k+1) · (k+1)! = C(n, k) · (n+1)!`, i.e.
`L(n, k) = C(n-1, k-1) n! / k!`. -/
theorem lah_succ_succ_mul_factorial :
    ∀ n k : ℕ, lah (n + 1) (k + 1) * (k + 1).factorial = n.choose k * (n + 1).factorial
  | 0, 0 => rfl
  | 0, k + 1 => by simp [lah_succ_succ]
  | n + 1, 0 => by
    rw [lah_one, Nat.choose_zero_right]
    simp
  | n + 1, k + 1 => by
    have ih1 := lah_succ_succ_mul_factorial n (k + 1)
    have ih2 := lah_succ_succ_mul_factorial n k
    rw [lah_succ_succ, Nat.factorial_succ (k + 1), Nat.choose_succ_succ',
      Nat.factorial_succ (n + 1)]
    have e : ((n + 1 + (k + 1) + 1) * lah (n + 1) (k + 1 + 1) + lah (n + 1) (k + 1)) *
        ((k + 1 + 1) * (k + 1).factorial) =
        (n + k + 3) * (lah (n + 1) (k + 1 + 1) * ((k + 1 + 1) * (k + 1).factorial)) +
          (k + 2) * (lah (n + 1) (k + 1) * (k + 1).factorial) := by ring
    rw [e, ← Nat.factorial_succ, ih1, ih2]
    have h := Nat.choose_succ_right_eq n k
    rcases lt_or_ge n k with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
      simp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k + d - k = d by omega] at h
    nlinarith [h]

end FTQCLean.Lah
