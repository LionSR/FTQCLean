/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Bertsekas' auction algorithm for the assignment problem

Persons `i : ι` are to be matched bijectively to objects `j : κ`.  Person `i` values object
`j` at `a i j`, and we seek a bijection `σ : ι ≃ κ` maximising `∑ a i (σ i)`.

The auction algorithm keeps prices `p j`.  An unassigned person `i` *bids* for an object `j*`
with the best net value `a i j* - p j*`.  It raises that price by the gap to its second-best
net value plus `ε > 0`, then takes `j*`.  The invariant is *ε-complementary slackness*: every
assigned person is within `ε` of its best net value.

## Main results

* `weak_duality`: for any prices `p`, every assignment has value at most
  `∑ᵢ maxⱼ (a i j - p j) + ∑ⱼ p j`.
* `value_ge_of_epsCS`: an assignment satisfying ε-CS is within `n ε` of optimal.
* `optimal_of_epsCS_int`: with integer values and `n ε < 1`, it is exactly optimal.
* `epsCS_of_le`: ε-CS of a person survives price increases on objects other than its own.
* `epsCS_bid`: after a bid, the bidder satisfies ε-CS for the object it wins.
-/

open Finset

namespace AssignmentAuction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ)

/-- ε-complementary slackness of person `i` assigned to object `j` at prices `p`. -/
def EpsCS (ε : ℝ) (p : κ → ℝ) (i : ι) (j : κ) : Prop := ∀ k, a i k - p k - ε ≤ a i j - p j

/-- Value of an assignment. -/
def value (σ : ι ≃ κ) : ℝ := ∑ i, a i (σ i)

lemma sum_price (σ : ι ≃ κ) (p : κ → ℝ) : ∑ i, p (σ i) = ∑ j, p j :=
  Equiv.sum_comp σ p

/-- **Weak duality.**  For any prices `p` and any upper bounds `π i ≥ a i k - p k`, every
assignment has value at most `∑ π i + ∑ p j`. -/
theorem weak_duality (p : κ → ℝ) (π : ι → ℝ) (hπ : ∀ i k, a i k - p k ≤ π i) (σ : ι ≃ κ) :
    value a σ ≤ ∑ i, π i + ∑ j, p j := by
  rw [value, ← sum_price σ p, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [hπ i (σ i)]

omit [Fintype κ] in
/-- **ε-optimality.**  If `τ` satisfies ε-CS at prices `p`, then every assignment `σ` has value
at most `value τ + n ε`. -/
theorem value_ge_of_epsCS {ε : ℝ} {p : κ → ℝ} {τ : ι ≃ κ} (hτ : ∀ i, EpsCS a ε p i (τ i))
    (σ : ι ≃ κ) : value a σ ≤ value a τ + Fintype.card ι * ε := by
  have : Fintype κ := Fintype.ofEquiv ι σ
  have h : ∀ i, a i (σ i) - p (σ i) ≤ a i (τ i) - p (τ i) + ε := fun i => by
    linarith [hτ i (σ i)]
  have hs := sum_le_sum fun i (_ : i ∈ univ) => h i
  simp only [sum_sub_distrib, sum_add_distrib, sum_price, sum_const, card_univ,
    nsmul_eq_mul] at hs
  rw [value, value]
  linarith

omit [Fintype κ] in
/-- **Exact optimality for integer data.**  If all values are integers and `n ε < 1`, an
assignment satisfying ε-CS is optimal. -/
theorem optimal_of_epsCS_int {ε : ℝ} {p : κ → ℝ} {τ : ι ≃ κ} (hτ : ∀ i, EpsCS a ε p i (τ i))
    (hint : ∀ i j, ∃ z : ℤ, a i j = z) (hε : Fintype.card ι * ε < 1) (σ : ι ≃ κ) :
    value a σ ≤ value a τ := by
  have hle := value_ge_of_epsCS a hτ σ
  have hZ : ∀ ρ : ι ≃ κ, ∃ z : ℤ, value a ρ = z := by
    intro ρ
    choose f hf using hint
    exact ⟨∑ i, f i (ρ i), by simp only [value, hf, Int.cast_sum]⟩
  obtain ⟨zσ, hσ⟩ := hZ σ
  obtain ⟨zτ, hτ'⟩ := hZ τ
  rw [hσ, hτ'] at hle ⊢
  have : (zσ : ℝ) < zτ + 1 := by linarith
  have : zσ < zτ + 1 := by exact_mod_cast this
  exact_mod_cast (show zσ ≤ zτ by omega)

omit [Fintype ι] [Fintype κ] in
/-- ε-CS of a person survives price increases that leave its own object's price unchanged. -/
theorem epsCS_of_le {ε : ℝ} {p p' : κ → ℝ} {i : ι} {j : κ} (h : EpsCS a ε p i j)
    (hle : ∀ k, p k ≤ p' k) (hj : p' j = p j) : EpsCS a ε p' i j := by
  intro k
  have := h k
  have := hle k
  rw [hj]
  linarith

variable [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- **The bid.**  Suppose person `i` finds the best object `j*` at prices `p`, and `w` bounds
its net value for every other object (the second-best net value, say), with `w` at most the best
net value.  The bid raises `p j*` by `γ = (a i j* - p j*) - w ≥ 0` plus `ε`.  At the new prices,
`i` satisfies ε-CS for `j*`, and no price decreased. -/
theorem epsCS_bid {ε : ℝ} (hε : 0 ≤ ε) (p : κ → ℝ) (i : ι) (jstar : κ) (w : ℝ)
    (hw : ∀ k, k ≠ jstar → a i k - p k ≤ w) (hwle : w ≤ a i jstar - p jstar) :
    let p' := Function.update p jstar (p jstar + ((a i jstar - p jstar) - w) + ε)
    EpsCS a ε p' i jstar ∧ ∀ k, p k ≤ p' k := by
  intro p'
  constructor
  · intro k
    by_cases hk : k = jstar
    · subst hk; linarith
    · simp only [p', Function.update_of_ne hk, Function.update_self]
      have := hw k hk
      linarith
  · intro k
    by_cases hk : k = jstar
    · subst hk
      simp only [p', Function.update_self]
      linarith
    · simp [p', Function.update_of_ne hk]

end AssignmentAuction
