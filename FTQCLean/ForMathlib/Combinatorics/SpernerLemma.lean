/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# Sperner's lemma for the triangle

Triangulate the triangle with vertices `(0,0)`, `(n,0)`, `(0,n)` by the grid: the vertices are
the lattice points `(i, j)` with `i + j ≤ n`, the *up* triangles are
`(i,j), (i+1,j), (i,j+1)` for `i + j + 1 ≤ n`, and the *down* triangles are
`(i+1,j), (i,j+1), (i+1,j+1)` for `i + j + 2 ≤ n`.

A *Sperner colouring* `c` with colours `0, 1, 2` uses no colour `2` on the bottom side, no
colour `1` on the left side and no colour `0` on the hypotenuse, and has `c (0,0) = 0`,
`c (n,0) = 1`.

* `SpernerLemma.sperner`: the number of rainbow (three-coloured) small triangles is odd.
* `SpernerLemma.exists_rainbow`: in particular there is one.
* `SpernerLemma.sum_range_E`: the one-dimensional lemma, a `{0,1}`-path from colour `0` to
  colour `1` changes colour an odd number of times.

The proof counts, modulo 2, the edges coloured `{0,1}` in each small triangle: one for a rainbow
triangle, zero or two otherwise. Interior edges lie in two triangles, and the only boundary
edges coloured `{0,1}` lie on the bottom side.

## References

* E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*, Abh. Math.
  Sem. Univ. Hamburg 6 (1928).
-/

namespace SpernerLemma

open Finset

/-- The edge indicator: `1` iff the two colours are `0` and `1`. -/
def E (a b : Fin 3) : ZMod 2 := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

/-- Three distinct colours. -/
def Rainbow (x y z : Fin 3) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

instance (x y z : Fin 3) : Decidable (Rainbow x y z) := by unfold Rainbow; infer_instance

/-- A triangle has an odd number of `{0,1}` edges iff it is rainbow. -/
theorem tri (x y z : Fin 3) :
    (if Rainbow x y z then 1 else 0 : ZMod 2) = E x y + E x z + E y z := by
  revert x y z; decide

theorem add_self' (x : ZMod 2) : x + x = 0 := by revert x; decide

/-- Indicator of colour `1`. -/
def ind (a : Fin 3) : ZMod 2 := if a = 1 then 1 else 0

theorem E_eq (a b : Fin 3) (ha : a ≠ 2) (hb : b ≠ 2) : E a b = ind a + ind b := by
  revert a b; decide

/-- **One-dimensional Sperner lemma.** -/
theorem sum_range_E (b : ℕ → Fin 3) (hb : ∀ i, b i ≠ 2) (k : ℕ) :
    ∑ i ∈ range k, E (b i) (b (i + 1)) = ind (b 0) + ind (b k) := by
  induction k with
  | zero => simp [add_self']
  | succ k ih =>
    rw [sum_range_succ, ih, E_eq _ _ (hb k) (hb (k + 1)), add_assoc, ← add_assoc (ind (b k)),
      add_self', zero_add]

/-- Up-triangle indices. -/
def P (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 + p.2 + 1 ≤ n

/-- Down-triangle indices. -/
def Q (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 + p.2 + 2 ≤ n

theorem mem_P {n : ℕ} {p : ℕ × ℕ} : p ∈ P n ↔ p.1 + p.2 + 1 ≤ n := by
  simp only [P, mem_filter, mem_product, mem_range]; omega

theorem mem_Q {n : ℕ} {p : ℕ × ℕ} : p ∈ Q n ↔ p.1 + p.2 + 2 ≤ n := by
  simp only [Q, mem_filter, mem_product, mem_range]; omega

variable (n : ℕ) (c : ℕ × ℕ → Fin 3)

/-- The number of rainbow small triangles. -/
def rainbowCount : ℕ :=
  ((P n).filter fun p => Rainbow (c p) (c (p.1 + 1, p.2)) (c (p.1, p.2 + 1))).card +
    ((Q n).filter fun p => Rainbow (c (p.1 + 1, p.2)) (c (p.1, p.2 + 1))
      (c (p.1 + 1, p.2 + 1))).card

/-- A Sperner colouring of the grid triangle. -/
structure IsSperner : Prop where
  bottom : ∀ i ≤ n, c (i, 0) ≠ 2
  left : ∀ j ≤ n, c (0, j) ≠ 1
  hyp : ∀ i j, i + j = n → c (i, j) ≠ 0
  origin : c (0, 0) = 0
  corner : c (n, 0) = 1

theorem shift_snd (F : ℕ × ℕ → ZMod 2) :
    ∑ p ∈ Q n, F (p.1, p.2 + 1) = ∑ p ∈ (P n).filter (fun p => 1 ≤ p.2), F p := by
  refine sum_nbij' (fun p => (p.1, p.2 + 1)) (fun p => (p.1, p.2 - 1)) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl)
  · simp only [mem_filter, mem_P, mem_Q] at hp ⊢; omega
  · simp only [mem_filter, mem_P, mem_Q] at hp ⊢; omega
  · simp
  · simp only [mem_filter, mem_P] at hp
    ext <;> simp; omega

theorem shift_fst (F : ℕ × ℕ → ZMod 2) :
    ∑ p ∈ Q n, F (p.1 + 1, p.2) = ∑ p ∈ (P n).filter (fun p => 1 ≤ p.1), F p := by
  refine sum_nbij' (fun p => (p.1 + 1, p.2)) (fun p => (p.1 - 1, p.2)) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl)
  · simp only [mem_filter, mem_P, mem_Q] at hp ⊢; omega
  · simp only [mem_filter, mem_P, mem_Q] at hp ⊢; omega
  · simp
  · simp only [mem_filter, mem_P] at hp
    ext <;> simp; omega

/-- Each sum over `P` splits along a predicate. -/
theorem split (F : ℕ × ℕ → ZMod 2) (q : ℕ × ℕ → Prop) [DecidablePred q] :
    ∑ p ∈ P n, F p = ∑ p ∈ (P n).filter q, F p + ∑ p ∈ (P n).filter (fun p => ¬ q p), F p :=
  (sum_filter_add_sum_filter_not _ _ _).symm

/-- **Sperner's lemma.** The number of rainbow triangles is odd. -/
theorem sperner (hc : IsSperner n c) : (rainbowCount n c : ZMod 2) = 1 := by
  set H : ℕ × ℕ → ZMod 2 := fun p => E (c p) (c (p.1 + 1, p.2))
  set V : ℕ × ℕ → ZMod 2 := fun p => E (c p) (c (p.1, p.2 + 1))
  set D : ℕ × ℕ → ZMod 2 := fun p => E (c (p.1 + 1, p.2)) (c (p.1, p.2 + 1))
  have hcount : (rainbowCount n c : ZMod 2) =
      (∑ p ∈ P n, (H p + V p + D p)) +
        ∑ p ∈ Q n, (D p + V (p.1 + 1, p.2) + H (p.1, p.2 + 1)) := by
    unfold rainbowCount
    push_cast
    rw [card_eq_sum_ones, card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, sum_filter, sum_filter]
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      rw [← tri]; simp only [Nat.cast_one]
    · refine sum_congr rfl fun p _ => ?_
      rw [← tri]; simp only [Nat.cast_one]
  rw [hcount, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  rw [shift_fst n (fun p => V p), shift_snd n (fun p => H p)]
  -- diagonal edges
  have hD : ∑ p ∈ P n, D p + ∑ p ∈ Q n, D p = 0 := by
    rw [split n D (fun p => p.1 + p.2 + 2 ≤ n)]
    have e : (P n).filter (fun p => p.1 + p.2 + 2 ≤ n) = Q n := by
      ext p; simp only [mem_filter, mem_P, mem_Q]; omega
    have z : ∑ p ∈ (P n).filter (fun p => ¬ p.1 + p.2 + 2 ≤ n), D p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      simp only [mem_filter, mem_P] at hp
      have h1 := hc.hyp (p.1 + 1) p.2 (by omega)
      have h2 := hc.hyp p.1 (p.2 + 1) (by omega)
      simp only [D, E, h1, h2, false_and, and_false, or_self, ↓reduceIte]
    rw [e, z, add_zero, add_self']
  -- vertical edges
  have hV : ∑ p ∈ P n, V p + ∑ p ∈ (P n).filter (fun p => 1 ≤ p.1), V p = 0 := by
    rw [split n V (fun p => 1 ≤ p.1)]
    have z : ∑ p ∈ (P n).filter (fun p => ¬ 1 ≤ p.1), V p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      simp only [mem_filter, mem_P] at hp
      have hp1 : p.1 = 0 := by omega
      have h1 := hc.left p.2 (by omega)
      have h2 := hc.left (p.2 + 1) (by omega)
      have e1 : c p = c (0, p.2) := by rw [← hp1]
      have e2 : c (p.1, p.2 + 1) = c (0, p.2 + 1) := by rw [hp1]
      simp only [V, E, e1, e2, h1, h2, and_false, false_and, or_self, ↓reduceIte]
    rw [z, add_zero, add_self']
  -- horizontal edges
  have hH : ∑ p ∈ P n, H p + ∑ p ∈ (P n).filter (fun p => 1 ≤ p.2), H p = 1 := by
    rw [split n H (fun p => 1 ≤ p.2), add_comm (∑ p ∈ (P n).filter (fun p => 1 ≤ p.2), H p),
      add_assoc, add_self', add_zero]
    have e : ∑ p ∈ (P n).filter (fun p => ¬ 1 ≤ p.2), H p = ∑ i ∈ range n, H (i, 0) := by
      refine sum_nbij' (fun p => p.1) (fun i => (i, 0)) (fun p hp => ?_) (fun i hi => ?_)
        (fun p hp => ?_) (fun i _ => rfl) (fun p hp => ?_)
      · simp only [mem_filter, mem_P, mem_range] at hp ⊢
        omega
      · simp only [mem_filter, mem_P, mem_range] at hi ⊢
        omega
      · simp only [mem_filter, mem_P] at hp
        ext <;> simp; omega
      · simp only [mem_filter, mem_P] at hp
        have : p = (p.1, 0) := by ext <;> simp; omega
        rw [← this]
    rw [e]
    have := sum_range_E (fun i => c (min i n, 0)) (fun i => hc.bottom _ (min_le_right _ _)) n
    simp only [Nat.zero_min, min_self, hc.origin, hc.corner] at this
    rw [show ∑ i ∈ range n, H (i, 0) = ∑ i ∈ range n, E (c (min i n, 0)) (c (min (i + 1) n, 0))
      from sum_congr rfl fun i hi => by
        rw [mem_range] at hi
        rw [min_eq_left hi.le, min_eq_left hi]]
    rw [this]; decide
  linear_combination hH + hV + hD

/-- **Sperner's lemma**: some small triangle is rainbow. -/
theorem exists_rainbow (hc : IsSperner n c) : 0 < rainbowCount n c := by
  by_contra h
  have := sperner n c hc
  rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at this
  exact absurd this (by decide)

end SpernerLemma
