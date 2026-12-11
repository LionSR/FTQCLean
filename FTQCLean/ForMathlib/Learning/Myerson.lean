/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Myerson's lemma for a discrete type space

A single-parameter agent has a private type `θ k` from an increasing list
`θ 0 ≤ θ 1 ≤ ⋯` (indexed by `ℕ`). A direct mechanism assigns to each report `j` an allocation
`x j` and a payment `p j`; type `k` reporting `j` gets utility `θ k · x j - p j`. The mechanism
is **incentive compatible** (`Myerson.IC`) if truthful reporting is optimal for every type.

* `Myerson.monotone_of_IC`: IC forces a monotone allocation (for strictly increasing types).
* `Myerson.pay_bounds`: IC pins payment differences between adjacent types,
  `θ k (x(k+1) - x k) ≤ p(k+1) - p k ≤ θ(k+1) (x(k+1) - x k)`.
* `Myerson.IC_of_local` (**local-to-global**): with a monotone allocation, the adjacent
  constraints imply all IC constraints.
* `Myerson.IC_myersonPay` (**Myerson's lemma**): every monotone allocation is implementable,
  with payments `p k = p 0 + ∑_{i<k} θ(i+1) (x(i+1) - x i)`.
* `Myerson.le_myersonPay` (**revenue maximality**): any IC payment rule with the same `p 0`
  charges each type at most this.

## References

* R. B. Myerson, *Optimal auction design*, Math. Oper. Res. 6 (1981).
* T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*, CUP 2016, Lecture 3.
-/

open Finset

namespace Myerson

/-- Incentive compatibility: no type gains by misreporting. -/
def IC (θ x p : ℕ → ℝ) : Prop := ∀ k j, θ k * x j - p j ≤ θ k * x k - p k

/-- **IC ⟹ monotone allocation.** -/
theorem monotone_of_IC {θ x p : ℕ → ℝ} (hθ : StrictMono θ) (h : IC θ x p) : Monotone x := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h1 := h k (k + 1)
  have h2 := h (k + 1) k
  have hlt := hθ (Nat.lt_succ_self k)
  by_contra hx
  push Not at hx
  nlinarith

/-- **Payment identity bounds** from the adjacent IC constraints. -/
theorem pay_bounds {θ x p : ℕ → ℝ} (h : IC θ x p) (k : ℕ) :
    θ k * (x (k + 1) - x k) ≤ p (k + 1) - p k ∧
      p (k + 1) - p k ≤ θ (k + 1) * (x (k + 1) - x k) := by
  have h1 := h k (k + 1)
  have h2 := h (k + 1) k
  constructor <;> nlinarith

/-- Adjacent IC constraints. -/
def LocalIC (θ x p : ℕ → ℝ) : Prop :=
  ∀ k, θ k * x (k + 1) - p (k + 1) ≤ θ k * x k - p k ∧
    θ (k + 1) * x k - p k ≤ θ (k + 1) * x (k + 1) - p (k + 1)

/-- **Local-to-global**: monotone allocation + adjacent constraints ⟹ incentive compatible. -/
theorem IC_of_local {θ x p : ℕ → ℝ} (hθ : Monotone θ) (hx : Monotone x) (h : LocalIC θ x p) :
    IC θ x p := by
  -- reporting upwards: `u(k → j) ≤ u(k → j - 1)` for `j > k`
  have up : ∀ k d, θ k * x (k + d) - p (k + d) ≤ θ k * x k - p k := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have hl := (h (k + d)).1
      have h1 : θ k ≤ θ (k + d) := hθ (Nat.le_add_right k d)
      have h2 : x (k + d) ≤ x (k + d + 1) := hx (Nat.le_succ _)
      have : θ k * x (k + (d + 1)) - p (k + (d + 1)) ≤ θ k * x (k + d) - p (k + d) := by
        rw [← add_assoc]
        nlinarith
      linarith
  -- reporting downwards: `u(k + d → k) ≤ u(k + d → k + d)`
  have down : ∀ k d, θ (k + d) * x k - p k ≤ θ (k + d) * x (k + d) - p (k + d) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have hl := (h (k + d)).2
      have h1 : θ (k + d) ≤ θ (k + d + 1) := hθ (Nat.le_succ _)
      have h2 : x k ≤ x (k + d) := hx (Nat.le_add_right k d)
      rw [← add_assoc]
      nlinarith
  intro k j
  rcases le_total k j with hkj | hjk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact up k d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact down j d

/-- Myerson's payment rule. -/
def myersonPay (θ x : ℕ → ℝ) (p₀ : ℝ) (k : ℕ) : ℝ :=
  p₀ + ∑ i ∈ range k, θ (i + 1) * (x (i + 1) - x i)

theorem myersonPay_succ (θ x : ℕ → ℝ) (p₀ : ℝ) (k : ℕ) :
    myersonPay θ x p₀ (k + 1) = myersonPay θ x p₀ k + θ (k + 1) * (x (k + 1) - x k) := by
  simp only [myersonPay, sum_range_succ]; ring

/-- **Myerson's lemma**: every monotone allocation is implementable by Myerson's payments. -/
theorem IC_myersonPay {θ x : ℕ → ℝ} (hθ : Monotone θ) (hx : Monotone x) (p₀ : ℝ) :
    IC θ x (myersonPay θ x p₀) := by
  refine IC_of_local hθ hx fun k => ?_
  rw [myersonPay_succ]
  have h1 : θ k ≤ θ (k + 1) := hθ (Nat.le_succ k)
  have h2 : x k ≤ x (k + 1) := hx (Nat.le_succ k)
  constructor <;> nlinarith

/-- **Revenue maximality** of Myerson's payments among IC payment rules with the same `p 0`. -/
theorem le_myersonPay {θ x p : ℕ → ℝ} (h : IC θ x p) (k : ℕ) :
    p k ≤ myersonPay θ x (p 0) k := by
  induction k with
  | zero => simp [myersonPay]
  | succ k ih =>
    rw [myersonPay_succ]
    linarith [(pay_bounds h k).2]

end Myerson
