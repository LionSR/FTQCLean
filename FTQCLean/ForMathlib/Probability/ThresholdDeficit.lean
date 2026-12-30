/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From a quadratic deficit to mean and lower tails

At each threshold up to `T`, bound the expected squared shortfall by
`A` times the expected capped cost on outcomes within `B` of passing.
Jensen gives a mean bound without a constant loss. Moving the test
threshold in steps of length `R+B` multiplies the cumulative mass
by at least `R²/(A*T)` at each step.
-/

namespace Finset

variable {Ω : Type*} [Fintype Ω] {p c : Ω → ℝ} {A B T a z R d : ℝ}

/-- An unnormalized quadratic shortfall inequality with a margin. -/
structure DeficitBound (p c : Ω → ℝ) (A B T : ℝ) : Prop where
  mass : ∀ y, 0 ≤ p y
  cost : ∀ y, 0 ≤ c y
  factor : 0 ≤ A
  margin : 0 ≤ B
  estimate : ∀ z : ℝ, 0 ≤ z → z ≤ T →
    ∑ y, p y * (z - min (c y) z) ^ 2 ≤ A * ∑ y with c y < z + B, p y * min (c y) z

namespace DeficitBound

variable (h : DeficitBound p c A B T)
include h

/-- **Mean bound.** The leading coefficient on the mean is one. -/
theorem le_mean_add_sqrt (hn : ∑ y, p y = 1) :
    T ≤ ∑ y, p y * c y + Real.sqrt (A * ∑ y, p y * c y) := by
  let m := ∑ y, p y * c y
  have h0 : 0 ≤ m := sum_nonneg fun y _ => mul_nonneg (h.mass y) (h.cost y)
  by_cases hm : m ≤ T
  case neg => exact le_add_of_le_of_nonneg (le_of_not_ge hm) (Real.sqrt_nonneg _)
  have ht : 0 ≤ T := h0.trans hm
  have h₁ : (T - m) ^ 2 ≤ ∑ y, p y * (T - min (c y) T) ^ 2 := by
    calc
      _ = ∑ y, p y * ((T - m) ^ 2 + 2 * (T - m) * (m - c y)) := by
        simp only [mul_add, mul_sub (p _) m, ← mul_assoc, mul_comm _ (2 * (T - m)),
          mul_assoc (2 * (T - m)), sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, hn]
        unfold m
        ring
      _ ≤ _ := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h.mass _)
        have hle := mul_le_mul_of_nonneg_left (min_le_left (c y) T) (sub_nonneg.2 hm)
        nlinarith only [hle, sq_nonneg (min (c y) T - m)]
  have h₂ : (T - m) ^ 2 ≤ A * m := by
    refine (h₁.trans (h.estimate T ht le_rfl)).trans (mul_le_mul_of_nonneg_left ?_ h.factor)
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (h.mass y)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
      mul_nonneg (h.mass y) (h.cost y))
  exact sub_le_iff_le_add'.1 (Real.le_sqrt_of_sq_le h₂)

/-- One step of the lower-tail recursion. -/
theorem tail_step (ha : 0 ≤ a) (hr : 0 < R) (hz : a + R ≤ T) :
    R ^ 2 * ∑ y with c y ≤ a, p y ≤ A * T * ∑ y with c y ≤ a + (R + B), p y := by
  have hz' := add_nonneg ha hr.le
  refine le_trans ?_ ((h.estimate _ hz' hz).trans ?_)
  · rw [mul_sum]
    refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun y _ _ => mul_nonneg (h.mass y) (sq_nonneg _)))
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (h.mass _)
    have hh := (min_le_left (c y) (a + R)).trans (mem_filter.1 hy).2
    exact pow_le_pow_left₀ hr.le (by linarith) _
  · rw [mul_assoc, mul_sum (a := T)]
    apply mul_le_mul_of_nonneg_left _ h.factor
    refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.2 ⟨mem_univ _, by rw [← add_assoc]; exact (mem_filter.1 hy).2.le⟩)
      (fun y _ _ => mul_nonneg (hz'.trans hz) (h.mass y)))
    rw [mul_comm (p y)]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hz) (h.mass _)

/-- Geometric decay in the number of available steps. For example
one can use `d = 2` and `R = sqrt (2*A*T)` when the scale is positive. -/
theorem pow_mul_tail_le {n : ℕ} (ha : 0 ≤ a) (hr : 0 < R) (hd : 0 ≤ d)
    (he : d * (A * T) ≤ R ^ 2) (hn : a + n * (R + B) ≤ T + B) :
    d ^ n * ∑ y with c y ≤ a, p y ≤ ∑ y, p y := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => h.mass y)
  | succ n ih =>
    push_cast at hn
    have hb := h.margin
    have hn' : a + (R + B) + n * (R + B) ≤ T + B := by linarith
    have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (add_nonneg hr.le hb)
    have ht : a + R ≤ T := by linarith
    rw [pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _))
      (ih (by positivity) hn')
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (h.tail_step ha hr ht) hd).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sum_nonneg fun y _ => h.mass y)

end DeficitBound

end Finset
