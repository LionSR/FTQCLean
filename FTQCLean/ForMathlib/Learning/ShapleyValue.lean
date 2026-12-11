/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Shapley value

A cooperative game on a finite set of players `N` is a function `v : Finset N → ℝ` (the worth
of each coalition). For an ordering `π : N ≃ Fin n` of the players, player `i`'s
**marginal contribution** is `v(P ∪ {i}) - v(P)`, where `P` is the set of players before `i`.
The **Shapley value** `ShapleyValue.shapley v i` is the average marginal contribution over all
`n!` orderings.

* `ShapleyValue.sum_marginal`: along any ordering the marginal contributions telescope to
  `v(N) - v(∅)`.
* `ShapleyValue.efficiency`: `∑ᵢ φᵢ(v) = v(N) - v(∅)`.
* `ShapleyValue.null_player`: a player who never contributes gets `0`.
* `ShapleyValue.symmetry`: if swapping `i` and `j` leaves `v` invariant, `φᵢ = φⱼ`.
* `ShapleyValue.linear`: `φ` is linear in `v`.

These are Shapley's axioms; Shapley (1953) showed they characterise `φ`.

## References

* L. S. Shapley, *A value for n-person games*, Contributions to the Theory of Games II (1953).
* M. Maschler, E. Solan, S. Zamir, *Game Theory*, CUP 2013, Ch. 18.
-/

open Finset

namespace ShapleyValue

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Orderings of the players. -/
abbrev Order (N : Type*) [Fintype N] := N ≃ Fin (Fintype.card N)

/-- The players before `i` in the ordering `π`. -/
def pred (π : Order N) (i : N) : Finset N := {j | π j < π i}

/-- Marginal contribution of `i` in the ordering `π`. -/
def marginal (v : Finset N → ℝ) (π : Order N) (i : N) : ℝ :=
  v (insert i (pred π i)) - v (pred π i)

/-- The Shapley value. -/
noncomputable def shapley (v : Finset N → ℝ) (i : N) : ℝ :=
  (∑ π : Order N, marginal v π i) / Fintype.card (Order N)

/-- The first `k` players of `π`. -/
def initial (π : Order N) (k : ℕ) : Finset N := {j | (π j : ℕ) < k}

omit [DecidableEq N] in
theorem pred_eq (π : Order N) (i : N) : pred π i = initial π (π i) := by
  ext j
  simp only [pred, initial, mem_filter, mem_univ, true_and]
  exact Fin.lt_def

theorem insert_pred_eq (π : Order N) (i : N) : insert i (pred π i) = initial π (π i + 1) := by
  ext j
  simp only [pred, initial, mem_insert, mem_filter, mem_univ, true_and, Fin.lt_def]
  constructor
  · rintro (rfl | h) <;> omega
  · intro h
    rcases Nat.lt_or_ge (π j : ℕ) (π i) with h' | h'
    · exact Or.inr h'
    · left
      exact π.injective (Fin.ext (by omega))

omit [DecidableEq N] in
theorem initial_zero (π : Order N) : initial π 0 = ∅ := by
  ext j; simp [initial]

omit [DecidableEq N] in
theorem initial_card (π : Order N) : initial π (Fintype.card N) = univ := by
  ext j; simp [initial]

/-- Marginal contributions along an ordering telescope. -/
theorem sum_marginal (v : Finset N → ℝ) (π : Order N) :
    ∑ i, marginal v π i = v univ - v ∅ := by
  have h : ∀ i, marginal v π i =
      (fun k : ℕ => v (initial π (k + 1)) - v (initial π k)) (π i) := by
    intro i; rw [marginal, insert_pred_eq, pred_eq]
  rw [sum_congr rfl fun i _ => h i,
    Equiv.sum_comp π (fun k : Fin _ => v (initial π (k + 1)) - v (initial π k)),
    Fin.sum_univ_eq_sum_range (fun k => v (initial π (k + 1)) - v (initial π k)),
    sum_range_sub (fun k => v (initial π k)), initial_card, initial_zero]

theorem card_order_pos : (0 : ℝ) < Fintype.card (Order N) := by
  have : Nonempty (Order N) := ⟨Fintype.equivFin N⟩
  exact_mod_cast Fintype.card_pos

/-- **Efficiency**. -/
theorem efficiency (v : Finset N → ℝ) : ∑ i, shapley v i = v univ - v ∅ := by
  simp only [shapley, ← sum_div]
  rw [sum_comm]
  simp only [sum_marginal, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ card_order_pos.ne']

/-- **Null player**. -/
theorem null_player (v : Finset N → ℝ) (i : N) (h : ∀ S, v (insert i S) = v S) :
    shapley v i = 0 := by
  simp [shapley, marginal, h]

/-- **Linearity**. -/
theorem linear (a : ℝ) (v w : Finset N → ℝ) (i : N) :
    shapley (fun S => a * v S + w S) i = a * shapley v i + shapley w i := by
  simp only [shapley, marginal]
  rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun π _ => by ring

/-- Reordering by the transposition of `i` and `j`. -/
def swapOrder (i j : N) (π : Order N) : Order N := (Equiv.swap i j).trans π

theorem pred_swapOrder (i j : N) (π : Order N) :
    pred (swapOrder i j π) j = (pred π i).map (Equiv.swap i j).toEmbedding := by
  ext k
  simp only [pred, swapOrder, Equiv.trans_apply, Equiv.swap_apply_right, mem_filter, mem_univ,
    true_and, mem_map_equiv, Equiv.symm_swap]

/-- **Symmetry**: players that can be swapped without changing `v` get the same value. -/
theorem symmetry (v : Finset N → ℝ) (i j : N)
    (h : ∀ S, v (S.map (Equiv.swap i j).toEmbedding) = v S) : shapley v j = shapley v i := by
  have hm : ∀ π, marginal v (swapOrder i j π) j = marginal v π i := by
    intro π
    rw [marginal, marginal, pred_swapOrder, h]
    congr 1
    rw [← h (insert i (pred π i)), map_insert]
    simp
  have hbij : ∑ π : Order N, marginal v (swapOrder i j π) j = ∑ π : Order N, marginal v π j := by
    refine Fintype.sum_equiv
      { toFun := swapOrder i j, invFun := swapOrder i j,
        left_inv := fun π => by ext x; simp [swapOrder],
        right_inv := fun π => by ext x; simp [swapOrder] } _ _ fun _ => rfl
  simp only [shapley, ← hbij, hm]

end ShapleyValue
