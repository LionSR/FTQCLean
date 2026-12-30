/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Growth of a fixed-radius Hamming ball with the block length

The growth factor is largest on the outer shell. Comparing ball
volumes therefore gives a comparison of falling factorials.
-/

open Finset

variable {q t n e a : ℕ}

theorem hammingBallCard_mono_length (q e : ℕ) (h : t ≤ n) :
    hammingBallCard q t e ≤ hammingBallCard q n e :=
  sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose j h)

/-- The ratio of two ball volumes is bounded by the corresponding
ratio for the outer shell, expressed without division. -/
theorem hammingBallCard_mul_choose_le (q e : ℕ) (h : t ≤ n) :
    hammingBallCard q n e * t.choose e ≤ hammingBallCard q t e * n.choose e := by
  rw [hammingBallCard, hammingBallCard, sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.1 hj)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hj')
  rw [mul_assoc, mul_assoc, Nat.choose_mul hj', Nat.choose_mul hj',
    ← mul_assoc, ← mul_assoc, mul_comm (n.choose j)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right h _))

theorem mul_choose_le_of_mul_ball_le (ht : t ≤ n)
    (h : a * hammingBallCard q t e ≤ hammingBallCard q n e) :
    a * t.choose e ≤ n.choose e := by
  apply Nat.le_of_mul_le_mul_left _ (hammingBallCard_pos q t e)
  rw [← mul_assoc, mul_comm _ a]
  exact (Nat.mul_le_mul_right _ h).trans (hammingBallCard_mul_choose_le q e ht)

/-- An integer power bound useful when `a` is exponential. -/
theorem mul_pow_le_of_mul_ball_le (ht : t ≤ n)
    (h : a * hammingBallCard q t e ≤ hammingBallCard q n e) :
    a * (t + 1 - e) ^ e ≤ n ^ e := by
  refine (Nat.mul_le_mul_left a (Nat.pow_sub_le_descFactorial t e)).trans
    (le_trans ?_ (Nat.descFactorial_le_pow n e))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm]
  exact Nat.mul_le_mul_left _ (mul_choose_le_of_mul_ball_le ht h)

/-- Exponential tilting of a Hamming ball with arbitrary alphabet. -/
theorem hammingBallCard_mul_pow_le (q n d : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (hammingBallCard q n d : ℝ) * t ^ d ≤ (1 + ((q - 1 : ℕ) : ℝ) * t) ^ n := by
  let a : ℝ := (q - 1 : ℕ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hsum : (1 + a * t) ^ n =
      ∑ j ∈ range (max d n + 1), (a * t) ^ j * (n.choose j : ℝ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    refine sum_subset (range_subset_range.2 (Nat.succ_le_succ (le_max_right _ _)))
      fun j _ hjn => ?_
    simp only [mem_range, not_lt] at hjn
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hsum, hammingBallCard, Nat.cast_sum, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (Nat.succ_le_succ (le_max_left d n))) fun _ _ _ => by positivity)
  refine sum_le_sum fun j hj => ?_
  rw [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h0 h1 (by simpa [Nat.lt_succ_iff] using hj)) (pow_nonneg ha _))
    (Nat.cast_nonneg _)
