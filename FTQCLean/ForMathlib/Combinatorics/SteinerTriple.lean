/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# Steiner triple systems: the divisibility conditions

A **Steiner triple system** on a `v`-element set is a family `B` of `3`-subsets (blocks) such
that every pair of distinct points lies in exactly one block.

**Theorem** (`mod_six`, Kirkman 1847). If an STS on `v ≥ 1` points exists then `v ≡ 1` or
`3 (mod 6)`. (Kirkman also proved the converse.)

**Proof** (double counting).
* `two_mul_replication`: each point `x` lies in `r` blocks with `2 r = v - 1`, since the blocks
  through `x` partition the other points into pairs; so `v` is odd.
* `six_mul_card`: counting ordered pairs of distinct points inside blocks, `6 #B = v (v - 1)`.
* An odd `v` with `6 ∣ v (v - 1)` is `1` or `3` mod `6`.

## References

* T. P. Kirkman, *On a problem in combinations*, Cambridge Dublin Math. J. 2 (1847).
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Ch. 19.
-/

open Finset

namespace SteinerTriple

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)}

/-- Each block has three points and each pair of distinct points is in exactly one block. -/
structure IsSTS (B : Finset (Finset V)) : Prop where
  card_block : ∀ b ∈ B, #b = 3
  pair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = 1

omit [Fintype V] in
theorem sum_ite_mem [Fintype V] (s : Finset V) : ∑ y, (if y ∈ s then 1 else 0) = #s := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

/-- **The replication number**: `2 · #{blocks through x} = v - 1`. -/
theorem two_mul_replication (h : IsSTS B) (x : V) :
    2 * #(B.filter fun b => x ∈ b) = Fintype.card V - 1 := by
  have hL : ∀ b ∈ B, ∑ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if x ∈ b then 2 else 0 := by
    intro b hb
    by_cases hx : x ∈ b
    · have : ∀ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if y ∈ b.erase x then 1 else 0 := by
        intro y; simp [hx, mem_erase, and_comm]
      rw [sum_congr rfl fun y _ => this y, sum_ite_mem, card_erase_of_mem hx, h.card_block b hb,
        ite_eq_left hx]
    · simp [hx]
  have hR : ∀ y, ∑ b ∈ B, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if y ≠ x then 1 else 0 := by
    intro y
    by_cases hy : y = x
    · simp [hy]
    · have : ∀ b : Finset V, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then (1 : ℕ) else 0) =
          if x ∈ b ∧ y ∈ b then 1 else 0 := by
        intro b; simp [hy]
      simp only [this, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [h.pair x y (Ne.symm hy)]
      simp [hy]
  have hcount := sum_comm (s := B) (t := (univ : Finset V))
    (f := fun b y => if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0)
  rw [sum_congr rfl hL, sum_congr rfl fun y _ => hR y] at hcount
  have h1 : ∑ b ∈ B, (if x ∈ b then 2 else 0) = 2 * #(B.filter fun b => x ∈ b) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ y : V, (if y ≠ x then 1 else 0) = Fintype.card V - 1 := by
    rw [sum_boole, filter_ne', card_erase_of_mem (mem_univ x), card_univ, Nat.cast_id]
  rw [← h1, hcount, h2]

/-- **The number of blocks**: `6 #B = v (v - 1)`. -/
theorem six_mul_card (h : IsSTS B) : 6 * #B = Fintype.card V * (Fintype.card V - 1) := by
  have hL : ∀ b ∈ B, ∑ x, ∑ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = 6 := by
    intro b hb
    have : ∀ x, ∑ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if x ∈ b then 2 else 0 := by
      intro x
      by_cases hx : x ∈ b
      · have : ∀ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if y ∈ b.erase x then 1 else 0 :=
          by intro y; simp [hx, mem_erase, and_comm]
        rw [sum_congr rfl fun y _ => this y, sum_ite_mem, card_erase_of_mem hx,
          h.card_block b hb, ite_eq_left hx]
      · simp [hx]
    simp only [this]
    rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter, h.card_block b hb]
  have hR : ∀ x y, ∑ b ∈ B, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) = if y ≠ x then 1 else 0 := by
    intro x y
    by_cases hy : y = x
    · simp [hy]
    · have : ∀ b : Finset V, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then (1 : ℕ) else 0) =
          if x ∈ b ∧ y ∈ b then 1 else 0 := by
        intro b; simp [hy]
      simp only [this, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [h.pair x y (Ne.symm hy)]
      simp [hy]
  have hcount : ∑ b ∈ B, ∑ x, ∑ y, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) =
      ∑ x, ∑ y, ∑ b ∈ B, (if x ∈ b ∧ y ∈ b ∧ y ≠ x then 1 else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [sum_congr rfl hL, sum_const, smul_eq_mul] at hcount
  simp only [hR] at hcount
  have h2 : ∀ x : V, ∑ y : V, (if y ≠ x then 1 else 0) = Fintype.card V - 1 := by
    intro x
    rw [sum_boole, filter_ne', card_erase_of_mem (mem_univ x), card_univ, Nat.cast_id]
  simp only [h2, sum_const, card_univ, smul_eq_mul] at hcount
  rw [mul_comm]
  exact hcount

/-- **Kirkman's condition**: `v ≡ 1` or `3 (mod 6)`. -/
theorem mod_six (h : IsSTS B) (hv : 1 ≤ Fintype.card V) :
    Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3 := by
  classical
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 hv
  have h1 := two_mul_replication h x
  have h2 := six_mul_card h
  set v := Fintype.card V
  have hodd : v % 2 = 1 := by omega
  have h6 : (v * (v - 1)) % 6 = 0 := by omega
  have : v % 6 = 1 ∨ v % 6 = 3 ∨ v % 6 = 5 := by omega
  rcases this with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exfalso
    rw [Nat.mul_mod, h', show (v - 1) % 6 = 4 by omega] at h6
    exact absurd h6 (by decide)

end SteinerTriple
