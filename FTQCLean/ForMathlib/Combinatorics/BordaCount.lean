/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Borda count and Condorcet winners and losers

Voters `N` rank alternatives `A` strictly (`u i : A → ℚ` injective). The **Borda score** of `x`
is the total number of (voter, alternative) pairs with the alternative ranked below `x`. Writing
`P x y` for the number of voters preferring `x` to `y`:

* `BordaCount.borda_eq_sum`: `borda x = ∑_y P x y` (the Borda score is the sum of pairwise
  supports).
* `BordaCount.P_add_P`: `P x y + P y x = |N|` for `x ≠ y`.
* `BordaCount.two_mul_sum_borda`: `2 ∑_x borda x = |A| (|A| - 1) |N|`, so the average Borda score
  is `(|A| - 1)|N| / 2`.
* `BordaCount.condorcetLoser_not_bordaWinner`: a **Condorcet loser** (beaten by every other
  alternative in pairwise majority) has a below-average Borda score, so it never wins the Borda
  count.
* `BordaCount.condorcetWinner_not_bordaLoser`: dually a Condorcet winner never comes last.

## References

* P. C. Fishburn, W. V. Gehrlein, *Borda's rule, positional voting, and Condorcet's simple
  majority principle*, Public Choice 28 (1976).
-/

namespace BordaCount

open Finset

variable {A N : Type*} [Fintype A] [Fintype N] (u : N → A → ℚ)

/-- Number of voters preferring `x` to `y`. -/
def P (x y : A) : ℕ := (univ.filter fun i => u i y < u i x).card

/-- The Borda score of `x`. -/
def borda (x : A) : ℕ := ∑ i, (univ.filter fun y => u i y < u i x).card

/-- `x` is a Condorcet loser: every other alternative beats it by a strict majority. -/
def CondorcetLoser (x : A) : Prop := ∀ y, y ≠ x → P u x y < P u y x

/-- `x` is a Condorcet winner. -/
def CondorcetWinner (x : A) : Prop := ∀ y, y ≠ x → P u y x < P u x y

/-- The Borda score is the sum of pairwise supports. -/
theorem borda_eq_sum (x : A) : borda u x = ∑ y, P u x y := by
  unfold borda P
  simp only [card_filter]
  exact sum_comm

omit [Fintype A] in
lemma P_self (x : A) : P u x x = 0 := by simp [P]

omit [Fintype A] in
/-- Pairwise supports are complementary. -/
theorem P_add_P (hu : ∀ i, Function.Injective (u i)) {x y : A} (hxy : x ≠ y) :
    P u x y + P u y x = Fintype.card N := by
  classical
  unfold P
  rw [← card_union_of_disjoint]
  · rw [← card_univ]
    congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy (u i y) (u i x) with h | h | h
    · exact Or.inl h
    · exact absurd (hu i h).symm hxy
    · exact Or.inr h
  · rw [disjoint_filter]
    intro i _ h h'
    exact lt_asymm h h'

/-- Twice the total Borda score is `|A| (|A| - 1) |N|`. -/
theorem two_mul_sum_borda (hu : ∀ i, Function.Injective (u i)) :
    2 * ∑ x, borda u x = Fintype.card A * (Fintype.card A - 1) * Fintype.card N := by
  classical
  simp only [borda_eq_sum]
  have hpair : ∀ x : A, ∑ y, P u x y + ∑ y, P u y x = (Fintype.card A - 1) * Fintype.card N := by
    intro x
    rw [← sum_add_distrib, ← sum_erase_add _ _ (mem_univ x), P_self, add_zero]
    rw [sum_congr rfl fun y hy => P_add_P u hu (ne_of_mem_erase hy).symm, sum_const,
      card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, Nat.cast_id, add_zero]
  have h := sum_congr rfl fun x (_ : x ∈ univ) => hpair x
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  rw [two_mul]
  conv_lhs => arg 2; rw [sum_comm]
  rw [h]
  ring

/-- A Condorcet loser has a below-average Borda score: `2 borda x < (|A| - 1)|N|`. -/
theorem two_mul_borda_lt_of_loser (hu : ∀ i, Function.Injective (u i)) {x : A}
    (hx : CondorcetLoser u x) (hA : 2 ≤ Fintype.card A) :
    2 * borda u x < (Fintype.card A - 1) * Fintype.card N := by
  classical
  rw [borda_eq_sum, ← sum_erase_add _ _ (mem_univ x), P_self, add_zero, mul_sum]
  have : ∀ y ∈ univ.erase x, 2 * P u x y < Fintype.card N := fun y hy => by
    have h1 := P_add_P u hu (ne_of_mem_erase hy).symm
    have h2 := hx y (ne_of_mem_erase hy)
    omega
  calc ∑ y ∈ univ.erase x, 2 * P u x y < ∑ _y ∈ univ.erase x, Fintype.card N :=
        sum_lt_sum_of_nonempty (by
          rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ]; omega) this
    _ = (Fintype.card A - 1) * Fintype.card N := by
        rw [sum_const, card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, Nat.cast_id]

/-- A Condorcet winner has an above-average Borda score: `(|A| - 1)|N| < 2 borda x`. -/
theorem lt_two_mul_borda_of_winner (hu : ∀ i, Function.Injective (u i)) {x : A}
    (hx : CondorcetWinner u x) (hA : 2 ≤ Fintype.card A) :
    (Fintype.card A - 1) * Fintype.card N < 2 * borda u x := by
  classical
  rw [borda_eq_sum, ← sum_erase_add _ _ (mem_univ x), P_self, add_zero, mul_sum]
  have : ∀ y ∈ univ.erase x, Fintype.card N < 2 * P u x y := fun y hy => by
    have h1 := P_add_P u hu (ne_of_mem_erase hy).symm
    have h2 := hx y (ne_of_mem_erase hy)
    omega
  calc (Fintype.card A - 1) * Fintype.card N = ∑ _y ∈ univ.erase x, Fintype.card N := by
        rw [sum_const, card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, Nat.cast_id]
    _ < ∑ y ∈ univ.erase x, 2 * P u x y :=
        sum_lt_sum_of_nonempty (by
          rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ]; omega) this

/-- **A Condorcet loser never wins the Borda count**: some alternative has a strictly higher
Borda score. -/
theorem condorcetLoser_not_bordaWinner (hu : ∀ i, Function.Injective (u i)) {x : A}
    (hx : CondorcetLoser u x) (hA : 2 ≤ Fintype.card A) : ∃ y, borda u x < borda u y := by
  classical
  by_contra h
  simp only [not_exists, not_lt] at h
  have hsum : ∑ y, borda u y ≤ Fintype.card A * borda u x := by
    calc ∑ y, borda u y ≤ ∑ _y : A, borda u x := sum_le_sum fun y _ => h y
      _ = Fintype.card A * borda u x := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have htot := two_mul_sum_borda u hu
  have hlt := two_mul_borda_lt_of_loser u hu hx hA
  have : Fintype.card A * (2 * borda u x) <
      Fintype.card A * ((Fintype.card A - 1) * Fintype.card N) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  nlinarith

/-- **A Condorcet winner never comes last in the Borda count.** -/
theorem condorcetWinner_not_bordaLoser (hu : ∀ i, Function.Injective (u i)) {x : A}
    (hx : CondorcetWinner u x) (hA : 2 ≤ Fintype.card A) : ∃ y, borda u y < borda u x := by
  classical
  by_contra h
  simp only [not_exists, not_lt] at h
  have hsum : Fintype.card A * borda u x ≤ ∑ y, borda u y := by
    calc Fintype.card A * borda u x = ∑ _y : A, borda u x := by
          rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ y, borda u y := sum_le_sum fun y _ => h y
  have htot := two_mul_sum_borda u hu
  have hlt := lt_two_mul_borda_of_winner u hu hx hA
  have : Fintype.card A * ((Fintype.card A - 1) * Fintype.card N) <
      Fintype.card A * (2 * borda u x) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  nlinarith

end BordaCount
