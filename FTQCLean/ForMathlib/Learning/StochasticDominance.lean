/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith

/-!
# First-order stochastic dominance

Lotteries `p, q` over the ordered outcomes `0 < 1 < ⋯ < n - 1` with the same total mass.
`p` *first-order stochastically dominates* `q` when every upper tail
`P(X ≥ k) = ∑_{k ≤ j < n} p j` is at least as large under `p` as under `q`.

* `StochasticDominance.abel`: Abel summation `E_p[u] = ∑_k (u k - u (k - 1)) P(X ≥ k)`;
* `StochasticDominance.fosd_iff` (Hadar–Russell, Hanoch–Levy 1969): `p` dominates `q` iff
  **every** expected-utility maximizer with increasing utility weakly prefers `p`;
* `StochasticDominance.mean_le`: dominance raises the mean.

## References

* J. Hadar, W. R. Russell, *Rules for ordering uncertain prospects*, Amer. Econ. Rev. 59
  (1969).
* G. Hanoch, H. Levy, *The efficiency analysis of choices involving risk*, Rev. Econ. Stud. 36
  (1969).
-/

open Finset

namespace StochasticDominance

variable (n : ℕ)

/-- The upper tail `P(X ≥ k)`. -/
def tail (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ (range n).filter (k ≤ ·), p j

/-- Increments of a utility (with `u (-1) = 0`). -/
def incr (u : ℕ → ℝ) (k : ℕ) : ℝ := u k - if k = 0 then 0 else u (k - 1)

/-- Expected utility. -/
def expect (p u : ℕ → ℝ) : ℝ := ∑ j ∈ range n, p j * u j

theorem sum_incr (u : ℕ → ℝ) (j : ℕ) : ∑ k ∈ range (j + 1), incr u k = u j := by
  induction j with
  | zero => simp [incr]
  | succ j ih => rw [sum_range_succ, ih]; simp [incr]

/-- **Abel summation.** -/
theorem abel (p u : ℕ → ℝ) : expect n p u = ∑ k ∈ range n, incr u k * tail n p k := by
  unfold expect tail
  have h : ∀ j ∈ range n, p j * u j = ∑ k ∈ range n, if k ≤ j then incr u k * p j else 0 :=
    fun j hj => by
      rw [← sum_incr u j, mul_sum, ← sum_filter]
      refine sum_congr ?_ fun k _ => mul_comm _ _
      ext k; simp only [mem_range, mem_filter] at hj ⊢; omega
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, sum_filter]

/-- `p` first-order stochastically dominates `q`. -/
def Dominates (p q : ℕ → ℝ) : Prop := ∀ k < n, tail n q k ≤ tail n p k

/-- **First-order stochastic dominance** is preference by all increasing utilities. -/
theorem fosd_iff (p q : ℕ → ℝ) (hmass : ∑ j ∈ range n, p j = ∑ j ∈ range n, q j) :
    Dominates n p q ↔ ∀ u : ℕ → ℝ, Monotone u → expect n q u ≤ expect n p u := by
  constructor
  · intro hd u hu
    rw [abel, abel]
    refine sum_le_sum fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : tail n p 0 = tail n q 0 := by simpa [tail] using hmass
      rw [this]
    · have : 0 ≤ incr u k := by
        simp only [incr, Nat.pos_iff_ne_zero.1 hk0, ↓reduceIte, sub_nonneg]
        exact hu (Nat.sub_le k 1)
      exact mul_le_mul_of_nonneg_left (hd k (mem_range.1 hk)) this
  · intro h k _
    have hu : Monotone fun j => if k ≤ j then (1 : ℝ) else 0 := fun a b hab => by
      by_cases ha : k ≤ a
      · simp [ha, ha.trans hab]
      · simp only [ha, ↓reduceIte]; split_ifs <;> norm_num
    have := h _ hu
    simpa [expect, tail, sum_filter] using this

/-- Dominance raises the mean. -/
theorem mean_le (p q : ℕ → ℝ) (hmass : ∑ j ∈ range n, p j = ∑ j ∈ range n, q j)
    (hd : Dominates n p q) : expect n q (fun j => j) ≤ expect n p (fun j => j) :=
  (fosd_iff n p q hmass).1 hd _ fun _ _ h => by exact_mod_cast h

end StochasticDominance
