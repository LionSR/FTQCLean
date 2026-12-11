/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From external to swap regret (Blum–Mansour)

A learner over a finite action set `A` plays distributions `p_t`.  Its *swap regret* against a
modification rule `φ : A → A` is
`∑_t ∑_j p_t(j) ℓ_t(j) - ∑_t ∑_j p_t(j) ℓ_t(φ j)`.
Low swap regret for every `φ` is what makes the empirical play an approximate correlated
equilibrium (see `NoRegret.isCE_of_swapRegret`).

**Blum–Mansour reduction.**  Run one external-regret algorithm per action `i`.  At time `t`,
algorithm `i` proposes `q_t(i, ·)`.  The master plays a stationary distribution `p_t` of the
stochastic matrix `q_t`: `∑_i p_t(i) q_t(i, j) = p_t(j)`.  It feeds algorithm `i` the scaled
losses `p_t(i) ℓ_t`.  Then the master's swap regret is at most the sum of the algorithms'
external regrets.

## Main results

* `master_loss_eq`: the master's loss is the sum of the algorithms' (scaled) losses.
* `swap_regret_le`: swap regret `≤ ∑_i R_i` for every swap rule `φ`.
* `swap_regret_le_uniform`: with `|A| = N` and each `R_i ≤ R`, swap regret `≤ N R`.
-/

open Finset

namespace SwapRegret

variable {A : Type*} [Fintype A]

/-- The master's cumulative loss. -/
def loss (T : ℕ) (p : ℕ → A → ℝ) (ℓ : ℕ → A → ℝ) : ℝ := ∑ t ∈ range T, ∑ j, p t j * ℓ t j

/-- Cumulative loss of the swapped strategy `j ↦ φ j`. -/
def swapLoss (T : ℕ) (p : ℕ → A → ℝ) (ℓ : ℕ → A → ℝ) (φ : A → A) : ℝ :=
  ∑ t ∈ range T, ∑ j, p t j * ℓ t (φ j)

/-- Swap regret. -/
def swapRegret (T : ℕ) (p : ℕ → A → ℝ) (ℓ : ℕ → A → ℝ) (φ : A → A) : ℝ :=
  loss T p ℓ - swapLoss T p ℓ φ

/-- **Master loss decomposition.**  If `p_t` is stationary for `q_t`, the master's loss equals
the total loss of the algorithms on their scaled loss sequences `p_t(i) ℓ_t`. -/
theorem master_loss_eq (T : ℕ) (p : ℕ → A → ℝ) (q : ℕ → A → A → ℝ) (ℓ : ℕ → A → ℝ)
    (hstat : ∀ t j, ∑ i, p t i * q t i j = p t j) :
    loss T p ℓ = ∑ i, ∑ t ∈ range T, ∑ j, q t i j * (p t i * ℓ t j) := by
  unfold loss
  rw [Finset.sum_comm (s := (univ : Finset A)) (t := range T)]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset A)) (t := (univ : Finset A))]
  refine sum_congr rfl fun j _ => ?_
  rw [← hstat t j, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- **Blum–Mansour.**  If each algorithm `i` has external regret at most `R i` on its loss
sequence `p_t(i) ℓ_t` against every fixed action, then the master's swap regret is at most
`∑_i R i`, for every swap rule `φ`. -/
theorem swap_regret_le (T : ℕ) (p : ℕ → A → ℝ) (q : ℕ → A → A → ℝ) (ℓ : ℕ → A → ℝ)
    (hstat : ∀ t j, ∑ i, p t i * q t i j = p t j) (R : A → ℝ)
    (hR : ∀ i a, ∑ t ∈ range T, ∑ j, q t i j * (p t i * ℓ t j) ≤
      ∑ t ∈ range T, p t i * ℓ t a + R i) (φ : A → A) :
    swapRegret T p ℓ φ ≤ ∑ i, R i := by
  unfold swapRegret
  rw [master_loss_eq T p q ℓ hstat]
  have h : ∑ i, ∑ t ∈ range T, ∑ j, q t i j * (p t i * ℓ t j) ≤
      ∑ i, (∑ t ∈ range T, p t i * ℓ t (φ i) + R i) := sum_le_sum fun i _ => hR i (φ i)
  have e : ∑ i, ∑ t ∈ range T, p t i * ℓ t (φ i) = swapLoss T p ℓ φ := by
    unfold swapLoss
    rw [sum_comm]
  rw [sum_add_distrib, e] at h
  linarith

/-- With `N = |A|` algorithms of regret at most `R` each, swap regret is at most `N R`. -/
theorem swap_regret_le_uniform (T : ℕ) (p : ℕ → A → ℝ) (q : ℕ → A → A → ℝ) (ℓ : ℕ → A → ℝ)
    (hstat : ∀ t j, ∑ i, p t i * q t i j = p t j) (R : ℝ)
    (hR : ∀ i a, ∑ t ∈ range T, ∑ j, q t i j * (p t i * ℓ t j) ≤
      ∑ t ∈ range T, p t i * ℓ t a + R) (φ : A → A) :
    swapRegret T p ℓ φ ≤ Fintype.card A * R := by
  have := swap_regret_le T p q ℓ hstat (fun _ => R) hR φ
  rwa [sum_const, card_univ, nsmul_eq_mul] at this

/-- Swap regret dominates external regret: the constant rule `φ ≡ a` recovers the comparison
with the fixed action `a` (when the `p_t` are probability vectors). -/
theorem swapLoss_const (T : ℕ) (p : ℕ → A → ℝ) (ℓ : ℕ → A → ℝ) (hp : ∀ t, ∑ j, p t j = 1)
    (a : A) : swapLoss T p ℓ (fun _ => a) = ∑ t ∈ range T, ℓ t a := by
  unfold swapLoss
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul, hp t, one_mul]

end SwapRegret
