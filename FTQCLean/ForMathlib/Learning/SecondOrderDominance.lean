/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.StochasticDominance
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Second-order stochastic dominance

Lotteries `p, q` over the outcomes `0 < 1 < ⋯ < n - 1` with equal total mass. `p`
*second-order stochastically dominates* `q` (`SecondOrderDominance.SSD`) if every integrated
tail `∑_{1 ≤ j ≤ k} P(X ≥ j) = E[min(X, k)]` (`SecondOrderDominance.intTail_eq`) is at least
as large under `p`.

* `SecondOrderDominance.ssd_iff` (Hadar–Russell, Hanoch–Levy, Rothschild–Stiglitz): `p`
  dominates `q` iff **every risk-averse** expected-utility maximizer (increasing, concave
  utility) weakly prefers `p`.
* `SecondOrderDominance.ssd_of_fosd`: first-order dominance implies second-order dominance.

**Proof.** By Abel summation (`StochasticDominance.abel`),
`E_p u - E_q u = ∑_{k ≥ 1} Δu(k) (P(X ≥ k) - Q(X ≥ k))`, and a second summation by parts
(`SecondOrderDominance.sum_mul_nonneg`) shows this is nonnegative when the increments `Δu` are
nonnegative and decreasing and the partial sums of the tail differences are nonnegative.
Conversely, the utilities `min(·, k)` are increasing and concave.

## References

* J. Hadar, W. R. Russell, *Rules for ordering uncertain prospects*, Amer. Econ. Rev. 59
  (1969).
* M. Rothschild, J. E. Stiglitz, *Increasing risk: I. A definition*, J. Econ. Theory 2 (1970).
-/

open Finset StochasticDominance

namespace SecondOrderDominance

variable (n : ℕ)

/-- The integrated tail `∑_{1 ≤ j ≤ k} P(X ≥ j)`. -/
def intTail (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, tail n p (j + 1)

/-- `p` second-order stochastically dominates `q`. -/
def SSD (p q : ℕ → ℝ) : Prop := ∀ k, intTail n q k ≤ intTail n p k

/-- Concavity of a sequence: decreasing increments. -/
def ConcaveSeq (u : ℕ → ℝ) : Prop := ∀ k, u (k + 2) - u (k + 1) ≤ u (k + 1) - u k

/-- The integrated tail is the expectation of `min(X, k)`. -/
theorem intTail_eq (p : ℕ → ℝ) (k : ℕ) :
    intTail n p k = expect n p fun j => ((min j k : ℕ) : ℝ) := by
  unfold intTail tail expect
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hf : (range k).filter (fun j => j + 1 ≤ i) = range (min i k) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- **Summation by parts**: nonnegative decreasing weights preserve nonnegativity of all
partial sums. -/
theorem sum_mul_nonneg (m : ℕ) : ∀ d c : ℕ → ℝ, (∀ i j, i ≤ j → j < m → d j ≤ d i) →
    (∀ j < m, 0 ≤ d j) → (∀ k ≤ m, 0 ≤ ∑ j ∈ range k, c j) →
    0 ≤ ∑ j ∈ range m, d j * c j := by
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro d c hd hd0 hc
    have key : ∑ j ∈ range (m + 1), d j * c j =
        d m * ∑ j ∈ range (m + 1), c j + ∑ j ∈ range m, (d j - d m) * c j := by
      rw [sum_range_succ, sum_range_succ, mul_add, mul_sum]
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [key]
    refine add_nonneg (mul_nonneg (hd0 m (by omega)) (hc _ le_rfl)) (ih _ c ?_ ?_ ?_)
    · intro i j hij hj
      have := hd i j hij (by omega)
      linarith
    · intro j hj
      have := hd j m hj.le (by omega)
      linarith
    · exact fun k hk => hc k (by omega)

theorem incr_succ (u : ℕ → ℝ) (k : ℕ) : incr u (k + 1) = u (k + 1) - u k := by
  simp [incr]

theorem incr_anti {u : ℕ → ℝ} (hc : ConcaveSeq u) {i j : ℕ} (h : i ≤ j) :
    u (j + 1) - u j ≤ u (i + 1) - u i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (hc j).trans ih

/-- **Second-order stochastic dominance** is preference by all risk-averse expected-utility
maximizers. -/
theorem ssd_iff (p q : ℕ → ℝ) (hmass : ∑ j ∈ range n, p j = ∑ j ∈ range n, q j) :
    SSD n p q ↔ ∀ u : ℕ → ℝ, Monotone u → ConcaveSeq u → expect n q u ≤ expect n p u := by
  constructor
  · intro h u hu hc
    rcases n with _ | m
    · simp [expect]
    rw [abel, abel, ← sub_nonneg, ← sum_sub_distrib, sum_range_succ']
    have h0 : tail (m + 1) p 0 = tail (m + 1) q 0 := by simpa [tail] using hmass
    rw [h0, sub_self, add_zero]
    have := sum_mul_nonneg m (fun k => incr u (k + 1))
      (fun k => tail (m + 1) p (k + 1) - tail (m + 1) q (k + 1))
      (fun i j hij _ => by simp only [incr_succ]; exact incr_anti hc hij)
      (fun j _ => by simp only [incr_succ, sub_nonneg]; exact hu (Nat.le_succ j))
      (fun k _ => by
        rw [sum_sub_distrib, sub_nonneg]
        exact h k)
    refine this.trans_eq (sum_congr rfl fun k _ => ?_)
    ring
  · intro h k
    rw [intTail_eq, intTail_eq]
    refine h _ (fun a b hab => by exact_mod_cast min_le_min_right k hab) fun j => ?_
    have h1 : min (j + 2) k + min j k ≤ 2 * min (j + 1) k := by omega
    have h2 : ((min (j + 2) k : ℕ) : ℝ) + (min j k : ℕ) ≤ 2 * ((min (j + 1) k : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith

/-- First-order dominance implies second-order dominance. -/
theorem ssd_of_fosd (p q : ℕ → ℝ) (hmass : ∑ j ∈ range n, p j = ∑ j ∈ range n, q j)
    (hd : Dominates n p q) : SSD n p q :=
  (ssd_iff n p q hmass).2 fun u hu _ => (fosd_iff n p q hmass).1 hd u hu

end SecondOrderDominance
