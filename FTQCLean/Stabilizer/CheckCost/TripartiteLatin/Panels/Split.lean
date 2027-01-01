/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Layout

/-!
# Splitting the edges of a complete tripartite panel

The parts have sizes `2l, 2l, 2a+1`. For each even-by-even
rectangle split by agreement of copy bits. The leftover
vertex in the odd part sends a different full row to each
side, compensating exactly for the extra double endpoints.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Split

abbrev Even (l : ℕ) := Bool × Fin l
abbrev Odd (a : ℕ) := Option (Even a)
abbrev V (l a : ℕ) := Hub (Odd a) (Even l)
abbrev ListSide (l a : ℕ) :=
  (Even l × Fin l) ⊕ (Bool × Even l × Fin a) ⊕ Even l

private abbrev All (l a : ℕ) :=
  (Even l × Even l) ⊕ ((Bool × Even l) × Odd a)

variable {l a : ℕ}

private def split : Bool × ListSide l a ≃ All l a where
  toFun
    | (s, .inl (x, j)) => .inl (x, s ^^ x.1, j)
    | (s, .inr (.inl (t, x, j))) => .inr ((t, x), some (s ^^ x.1, j))
    | (s, .inr (.inr x)) => .inr ((!s, x), none)
  invFun
    | .inl (x, r, j) => (r ^^ x.1, .inl (x, j))
    | .inr ((t, x), some (r, j)) => (r ^^ x.1, .inr (.inl (t, x, j)))
    | .inr ((t, x), none) => (!t, .inr (.inr x))
  left_inv := by rintro ⟨s, ⟨x, j⟩ | ⟨t, x, j⟩ | x⟩ <;> simp
  right_inv := by rintro (⟨x, r, j⟩ | ⟨⟨t, x⟩, _ | ⟨r, j⟩⟩) <;> simp

private def edge : All l a → V l a × V l a
  | .inl (x, y) => (.inr (false, x), .inr (true, y))
  | .inr (p, h) => (.inr p, .inl h)

private theorem distinct : Injective (ends ∘ edge (l := l) (a := a)) := by
  rintro (⟨x, y⟩ | ⟨p, h⟩) (⟨u, v⟩ | ⟨q, k⟩) he
  · simpa [ends_eq, edge] using he
  · simp [ends_eq, edge] at he
  · simp [ends_eq, edge] at he
  simpa [ends_eq, edge] using he

private def occurs (v : V l a) (s : Bool) (w : ListSide l a) : ℕ :=
  if v ∈ ends (edge (split (s, w))) then 1 else 0

private def flip : Equiv.Perm (Even l) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private theorem cross_balance (v : V l a) :
    ∑ w, occurs v false (.inl w) = ∑ w, occurs v true (.inl w) := by
  rcases v with h | ⟨_ | _, y⟩
  · simp [occurs, split, edge, ends]
  · simp [occurs, split, edge, ends]
  apply Fintype.sum_equiv (Equiv.prodCongr flip (Equiv.refl _))
  rintro ⟨⟨r, i⟩, j⟩
  cases r <;> simp [occurs, split, edge, ends, flip]

private theorem even_balance (v : V l a) :
    ∑ w, occurs v false (.inr (.inl w)) = ∑ w, occurs v true (.inr (.inl w)) := by
  rcases v with h | p
  · apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr flip (Equiv.refl _)))
    rintro ⟨t, ⟨r, i⟩, j⟩
    cases r <;> simp [occurs, split, edge, ends, flip]
  simp [occurs, split, edge, ends]

private theorem odd_balance (v : V l a) :
    (∑ w, occurs v false (.inr (.inr w))) + bias false v =
      (∑ w, occurs v true (.inr (.inr w))) + bias true v := by
  rcases v with h | ⟨_ | _, x⟩ <;> simp [occurs, split, edge, ends, bias]

def pairs (l a : ℕ) : Pairs (Odd a) (Even l) (ListSide l a) where
  x s w := (edge (split (s, w))).1
  y s w := (edge (split (s, w))).2
  apart := by
    intro s w
    rcases split (s, w) with ⟨x, y⟩ | ⟨p, h⟩ <;> simp [edge]
  simple := distinct.comp split.injective
  balance := by
    intro v
    rw [card_filter, card_filter]
    change (∑ w, occurs v false w) + _ = (∑ w, occurs v true w) + _
    simp only [Fintype.sum_sum_type, cross_balance, even_balance, add_assoc, odd_balance]

def part (b : Bool) : Even l ↪ V l a :=
  ⟨fun x => .inr (b, x), by intro x y; simp⟩

def panel (l a : ℕ) : Piece (V l a) where
  a := univ.map (part false)
  b := univ.map (part true)
  c := univ.map .inl

theorem tally (f : V l a → V l a → F2) :
    total (panel l a) f = ∑ s, ∑ w, f ((pairs l a).x s w) ((pairs l a).y s w) := by
  let g := fun p : All l a => f (edge p).1 (edge p).2
  have he := split.sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at he
  refine Eq.trans ?_ he.symm
  simp only [total, panel, sum_map, Fintype.sum_prod_type, g, edge, part,
    Embedding.inl_apply, Fintype.sum_bool]
  ac_rfl

theorem valid : (panel l a).Valid := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  all_goals
    intro j hj hk
    obtain ⟨x, _, rfl⟩ := mem_map.mp hj
    obtain ⟨y, _, he⟩ := mem_map.mp hk
    cases he

def block (hl : 2 ≤ l) (a : ℕ) : Heavy (V l a) Unit := by
  have ha : 4 ≤ #(panel l a).a := by simp [panel, Even]; omega
  have hb : 4 ≤ #(panel l a).b := by simp [panel, Even]; omega
  exact ⟨fun _ => panel l a, fun _ => valid, fun _ => Piece.cuts_large ha hb,
    fun _ _ he => Prod.ext (Subsingleton.elim _ _) (Piece.cuts_unique valid ha hb he)⟩

def layout (hl : 2 ≤ l) (a : ℕ) : Layout (pairs l a) Unit Empty :=
  Layout.basic (block hl a) (fun f => by simpa [block] using tally f)

theorem price (hl : 2 ≤ l) : (layout hl a).price = 4 * l + 2 * a + 1 := by
  simp [Layout.price, layout, Layout.basic, block, panel, Piece.price, Even, Odd]
  omega

theorem count (l a : ℕ) : Fintype.card (ListSide l a) = 2 * l * (l + 2 * a + 1) := by
  simp only [ListSide, Even, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  ring

end Split

end Symp.Checks.TripartiteLatin
