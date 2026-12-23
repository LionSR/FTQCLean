/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The first fundamental theorem of welfare economics

An exchange economy has agents `ι` with utilities `u i` over bundles `Fin m → ℝ` of `m` goods
and endowments `ω i`. At prices `p ≥ 0`, agent `i` can afford the bundles `z ≥ 0` with
`p · z ≤ p · ω i`. A *Walrasian equilibrium* is a price vector and an allocation `x` in which
every agent maximizes utility over their budget set and markets clear (`∑ x ≤ ∑ ω`).

**Theorem** (`WelfareTheorem.first_welfare`; Arrow 1951, Debreu 1951). If preferences are
*locally nonsatiated*, every Walrasian equilibrium allocation is **Pareto efficient**: no
feasible allocation makes everyone weakly and someone strictly better off.

Along the way: budgets bind and the value of excess demand vanishes (**Walras' law**,
`WelfareTheorem.walras_law`).

**Proof.** A bundle an agent strictly prefers must cost more than their wealth (else they would
have bought it), and by local nonsatiation a bundle weakly preferred costs at least their wealth
(`WelfareTheorem.cost_ge_of_le`). Summing, a Pareto improvement costs more than the total
endowment, contradicting feasibility.

## References

* K. J. Arrow, *An extension of the basic theorems of classical welfare economics*, Proc. Second
  Berkeley Symp. (1951).
* A. Mas-Colell, M. D. Whinston, J. R. Green, *Microeconomic Theory*, §16.C.
-/

open Finset

namespace WelfareTheorem

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- Value of a bundle at prices `p`. -/
def cost (p z : Fin m → ℝ) : ℝ := ∑ k, p k * z k

/-- The bundle is in the consumption set. -/
def Nonneg (z : Fin m → ℝ) : Prop := ∀ k, 0 ≤ z k

/-- Local nonsatiation: arbitrarily close to any bundle there is a strictly better one. -/
def LocallyNonsatiated (u : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ z, Nonneg z → ∀ ε > 0, ∃ z', Nonneg z' ∧ (∀ k, |z' k - z k| ≤ ε) ∧ u z < u z'

/-- `x` is a Walrasian equilibrium allocation at prices `p`. -/
structure IsWalrasian (u : ι → (Fin m → ℝ) → ℝ) (ω x : ι → Fin m → ℝ) (p : Fin m → ℝ) :
    Prop where
  price_nonneg : ∀ k, 0 ≤ p k
  nonneg : ∀ i, Nonneg (x i)
  budget : ∀ i, cost p (x i) ≤ cost p (ω i)
  optimal : ∀ i z, Nonneg z → cost p z ≤ cost p (ω i) → u i z ≤ u i (x i)
  clear : ∀ k, ∑ i, x i k ≤ ∑ i, ω i k

/-- `y` Pareto dominates `x`. -/
def ParetoDominates (u : ι → (Fin m → ℝ) → ℝ) (y x : ι → Fin m → ℝ) : Prop :=
  (∀ i, u i (x i) ≤ u i (y i)) ∧ ∃ i, u i (x i) < u i (y i)

theorem cost_le_of_close {p z z' : Fin m → ℝ} (hp : ∀ k, 0 ≤ p k) {ε : ℝ}
    (h : ∀ k, |z' k - z k| ≤ ε) : cost p z' ≤ cost p z + ε * ∑ k, p k := by
  unfold cost
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have := (abs_le.1 (h k)).2
  nlinarith [hp k]

/-- A strictly preferred bundle costs more than the agent's wealth. -/
theorem cost_gt_of_lt {u : ι → (Fin m → ℝ) → ℝ} {ω x : ι → Fin m → ℝ} {p : Fin m → ℝ}
    (hW : IsWalrasian u ω x p) {i : ι} {z : Fin m → ℝ} (hz : Nonneg z)
    (h : u i (x i) < u i z) : cost p (ω i) < cost p z := by
  by_contra hc
  exact absurd (hW.optimal i z hz (not_lt.1 hc)) (not_le.2 h)

/-- With local nonsatiation, a weakly preferred bundle costs at least the agent's wealth. -/
theorem cost_ge_of_le {u : ι → (Fin m → ℝ) → ℝ} {ω x : ι → Fin m → ℝ} {p : Fin m → ℝ}
    (hW : IsWalrasian u ω x p) (hL : ∀ i, LocallyNonsatiated (u i)) {i : ι}
    {z : Fin m → ℝ} (hz : Nonneg z) (h : u i (x i) ≤ u i z) : cost p (ω i) ≤ cost p z := by
  by_contra hc
  rw [not_le] at hc
  set gap := cost p (ω i) - cost p z
  have hgap : 0 < gap := by simp only [gap]; linarith
  set S := ∑ k, p k
  have hS : 0 ≤ S := sum_nonneg fun k _ => hW.price_nonneg k
  obtain ⟨z', hz', hclose, hbetter⟩ := hL i z hz (gap / (S + 1)) (by positivity)
  have hc' := cost_le_of_close hW.price_nonneg hclose
  have : gap / (S + 1) * S < gap := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have := cost_gt_of_lt hW hz' (lt_of_le_of_lt h hbetter)
  linarith

/-- Budgets bind: with local nonsatiation, each agent spends their whole wealth. -/
theorem budget_binds {u : ι → (Fin m → ℝ) → ℝ} {ω x : ι → Fin m → ℝ} {p : Fin m → ℝ}
    (hW : IsWalrasian u ω x p) (hL : ∀ i, LocallyNonsatiated (u i)) (i : ι) :
    cost p (x i) = cost p (ω i) :=
  le_antisymm (hW.budget i) (cost_ge_of_le hW hL (hW.nonneg i) le_rfl)

/-- **Walras' law**: the value of aggregate excess demand is zero. -/
theorem walras_law {u : ι → (Fin m → ℝ) → ℝ} {ω x : ι → Fin m → ℝ} {p : Fin m → ℝ}
    (hW : IsWalrasian u ω x p) (hL : ∀ i, LocallyNonsatiated (u i)) :
    ∑ k, p k * (∑ i, x i k - ∑ i, ω i k) = 0 := by
  have h := sum_congr rfl fun i (_ : i ∈ univ) => budget_binds hW hL i
  unfold cost at h
  rw [sum_comm, sum_comm (f := fun i k => p k * ω i k)] at h
  simp only [mul_sub, sum_sub_distrib, mul_sum, h, sub_self]

/-- **First welfare theorem**: Walrasian equilibria are Pareto efficient. -/
theorem first_welfare {u : ι → (Fin m → ℝ) → ℝ} {ω x : ι → Fin m → ℝ} {p : Fin m → ℝ}
    (hW : IsWalrasian u ω x p) (hL : ∀ i, LocallyNonsatiated (u i)) (y : ι → Fin m → ℝ)
    (hy : ∀ i, Nonneg (y i)) (hfeas : ∀ k, ∑ i, y i k ≤ ∑ i, ω i k) :
    ¬ ParetoDominates u y x := by
  rintro ⟨hweak, i₀, hstrict⟩
  have h1 : ∑ i, cost p (ω i) < ∑ i, cost p (y i) :=
    sum_lt_sum (fun i _ => cost_ge_of_le hW hL (hy i) (hweak i))
      ⟨i₀, mem_univ _, cost_gt_of_lt hW (hy i₀) hstrict⟩
  have h2 : ∑ i, cost p (y i) ≤ ∑ i, cost p (ω i) := by
    unfold cost
    rw [sum_comm, sum_comm (f := fun i k => p k * ω i k)]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hfeas k) (hW.price_nonneg k)
  linarith

end WelfareTheorem
