/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Ski rental: the break-even strategy is optimally competitive

Renting skis costs `1` per day and buying costs `B ≥ 1`; the number of skiing days `d` is
revealed online (the season may end after any day). A deterministic strategy is a day `k ≥ 1`
on which to buy, renting on days `1, …, k - 1`.

* `SkiRental.cost k d`: the cost of strategy `k` if the season lasts `d` days;
  `SkiRental.opt d = min d B` is the offline optimum.
* `SkiRental.break_even` (**upper bound**): buying on day `B` costs at most `(2 - 1/B)` times
  the optimum, `B · cost B d ≤ (2B - 1) · opt d`.
* `SkiRental.lower_bound`: no deterministic strategy does better: for every `k ≥ 1`, the
  adversary that ends the season on day `k` forces `B · cost k k ≥ (2B - 1) · opt k`.

So the competitive ratio of deterministic ski rental is exactly `2 - 1/B`.

## References

* A. R. Karlin, M. S. Manasse, L. Rudolph, D. D. Sleator, *Competitive snoopy caching*,
  Algorithmica 3 (1988).
* A. Borodin, R. El-Yaniv, *Online Computation and Competitive Analysis*, CUP 1998, §1.
-/

namespace SkiRental

/-- Cost of buying on day `k` when the season lasts `d` days. -/
def cost (B k d : ℕ) : ℕ := if d < k then d else k - 1 + B

/-- Offline optimum. -/
def opt (B d : ℕ) : ℕ := min d B

theorem opt_le_cost (B k d : ℕ) (hk : 1 ≤ k) : opt B d ≤ cost B k d := by
  unfold opt cost
  split_ifs <;> omega

/-- **Break-even strategy**: buying on day `B` is `(2 - 1/B)`-competitive. -/
theorem break_even (B d : ℕ) : B * cost B B d ≤ (2 * B - 1) * opt B d := by
  unfold cost opt
  split_ifs with h
  · rw [min_eq_left h.le]
    exact Nat.mul_le_mul_right d (by omega)
  · rw [min_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos B with hB | hB
    · simp [hB]
    · have : B - 1 + B = 2 * B - 1 := by omega
      rw [this, mul_comm]

/-- **Lower bound**: every deterministic strategy has competitive ratio at least `2 - 1/B`,
witnessed by the season ending on the purchase day. -/
theorem lower_bound (B k : ℕ) (hk : 1 ≤ k) : (2 * B - 1) * opt B k ≤ B * cost B k k := by
  unfold cost opt
  simp only [lt_irrefl, ↓reduceIte]
  rcases Nat.eq_zero_or_pos B with hB | hB
  · simp [hB]
  have e1 : ((2 * B - 1 : ℕ) : ℤ) = 2 * B - 1 := by omega
  have e2 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
  rcases le_total k B with hkB | hkB
  · rw [min_eq_left hkB]
    zify
    rw [e1, e2]
    have h1 : (0 : ℤ) ≤ B - k := by omega
    have h2 : (0 : ℤ) ≤ B - 1 := by omega
    nlinarith [mul_nonneg h1 h2]
  · rw [min_eq_right hkB]
    zify
    rw [e1, e2]
    have h1 : (0 : ℤ) ≤ k - B := by omega
    nlinarith [mul_nonneg h1 (show (0 : ℤ) ≤ B by omega)]

/-- The competitive ratio `2 - 1/B` is attained exactly by the break-even strategy: any other
purchase day `k ≠ B` is strictly worse on its adversarial input when `B ≥ 2`. -/
theorem lower_bound_strict (B k : ℕ) (hk : 1 ≤ k) (hB : 2 ≤ B) (hkB : k ≠ B) :
    (2 * B - 1) * opt B k < B * cost B k k := by
  unfold cost opt
  simp only [lt_irrefl, ↓reduceIte]
  have e1 : ((2 * B - 1 : ℕ) : ℤ) = 2 * B - 1 := by omega
  have e2 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
  rcases lt_or_gt_of_ne hkB with h | h
  · rw [min_eq_left h.le]
    zify
    rw [e1, e2]
    have h1 : (0 : ℤ) < B - k := by omega
    have h2 : (0 : ℤ) < B - 1 := by omega
    nlinarith [mul_pos h1 h2]
  · rw [min_eq_right h.le]
    zify
    rw [e1, e2]
    have h1 : (0 : ℤ) < k - B := by omega
    nlinarith [mul_pos h1 (show (0 : ℤ) < B by omega)]

end SkiRental
