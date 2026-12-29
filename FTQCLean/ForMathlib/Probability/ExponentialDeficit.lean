/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Mean from exponential lower tails without an additive loss

If the cumulative probability of an integer-valued cost through
threshold `a` is at most `exp (c*a - x)`, then the mean is at least
`x * (1 - exp (-c)) / c`. Equality is possible for a Bernoulli cost
with mass `exp (-c)` at zero and `x = c`. No normalization is required.
-/

open Real

namespace Finset

private theorem exp_secant {x c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hx' : x ≤ c) :
    x * (1 - exp (-c)) ≤ c * (1 - exp (-x)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-c)) (Set.mem_univ 0)
    (div_nonneg hx hc.le) (sub_nonneg.2 ((div_le_one hc).2 hx')) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_neg, div_mul_cancel₀ _ hc.ne', exp_zero,
    mul_one] at h
  have ht := mul_le_mul_of_nonneg_left h hc.le
  field_simp at ht
  linarith

/-- A sharp homogeneous mean bound for geometrically growing lower tails. -/
theorem mean_ge_of_exponential_tails {α : Type*} [Fintype α] {p : α → ℝ} {w : α → ℕ}
    {x c : ℝ} (hp : ∀ y, 0 ≤ p y) (hc : 0 < c)
    (h : ∀ a : ℕ, (∑ y with w y ≤ a, p y) ≤ exp (c * a - x) * ∑ y, p y) :
    x * (1 - exp (-c)) * ∑ y, p y ≤ c * ∑ y, p y * w y := by
  have hm : 0 ≤ ∑ y, p y := sum_nonneg fun y _ => hp y
  have he : 0 ≤ 1 - exp (-c) := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
  have hn (u : α → ℕ) : 0 ≤ c * ∑ y, p y * u y :=
    mul_nonneg hc.le (sum_nonneg fun y _ => mul_nonneg (hp y) (Nat.cast_nonneg _))
  obtain ⟨n, hn'⟩ := exists_nat_gt (x / c)
  have hxc := ((div_lt_iff₀ hc).1 hn').le
  clear hn'
  induction n generalizing x w with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hxc
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hxc he) hm).trans
      (hn w)
  | succ n ih =>
    by_cases hx : x ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx he) hm).trans
        (hn w)
    let v (y) := w y - 1
    let u := min x c
    have hu : 0 ≤ u := le_min (by linarith) hc.le
    have ht := h 0
    rw [Nat.cast_zero, mul_zero, zero_sub] at ht
    have h0 := ht.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.2 (neg_le_neg (min_le_left x c))) hm)
    have h1 := mul_le_mul_of_nonneg_right (exp_secant hc hu (min_le_right x c)) hm
    have hs : (∑ y, p y * (w y : ℝ)) =
        (∑ y, p y) - (∑ y with w y ≤ 0, p y) + (∑ y, p y * (v y : ℝ)) := by
      rw [sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases Nat.eq_zero_or_pos (w y) with hy | hy
      · simp [v, hy]
      · rw [ite_eq_right (by omega), show v y = w y - 1 by rfl, Nat.cast_sub hy]
        push_cast
        ring
    have h2 : u * (1 - exp (-c)) * ∑ y, p y ≤
        c * ((∑ y, p y) - ∑ y with w y ≤ 0, p y) := by
      linarith only [h1, mul_le_mul_of_nonneg_left h0 hc.le]
    rw [hs, mul_add]
    by_cases hl : x ≤ c
    · rw [show x = u from (min_eq_left hl).symm]
      exact h2.trans (le_add_of_nonneg_right (hn v))
    have h3 : (x - c) * (1 - exp (-c)) * ∑ y, p y ≤ c * ∑ y, p y * v y := by
      apply ih
      · intro a
        have hf : (univ.filter fun y => v y ≤ a) = univ.filter fun y => w y ≤ a + 1 := by
          ext y
          simp only [mem_filter, mem_univ, true_and, v]
          omega
        rw [hf, show c * (a : ℝ) - (x - c) = c * ↑(a + 1) - x by push_cast; ring]
        exact h (a + 1)
      · rw [Nat.cast_succ] at hxc
        linarith
    rw [show u = c from min_eq_right (by linarith)] at h2
    linarith only [h2, h3]

end Finset
