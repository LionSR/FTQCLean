/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Layout

/-!
# The edges of a panel with unequal outer parts

Pair the vertices in each of the three parts, leaving one
extra vertex in the odd part. Every pair of pairs from different
parts gives a tile with four edges. At the extra vertex, one
edge per outer vertex compensates for its endpoint on the board.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin.Unequal

open PairedLatin

abbrev Outer (l r : ℕ) := Fin l ⊕ Fin r
abbrev Center (a : ℕ) := Option (Fin a × Bool)
abbrev V (l r a : ℕ) := Hub (Center a) (Outer l r)
abbrev Tile (l r a : ℕ) := (Fin l × Fin r) ⊕ (Outer l r × Fin a)
abbrev Index (l r a : ℕ) := (Tile l r a × Bool × Bool) ⊕ (Bool × Outer l r)

variable {l r a : ℕ}

def left : Fin l × Bool ↪ V l r a :=
  ⟨fun x => .inr (x.2, .inl x.1), by rintro ⟨i, b⟩ ⟨j, c⟩; simp [and_comm]⟩

def right : Fin r × Bool ↪ V l r a :=
  ⟨fun x => .inr (x.2, .inr x.1), by rintro ⟨i, b⟩ ⟨j, c⟩; simp [and_comm]⟩

def panel (l r a : ℕ) : Piece (V l r a) where
  a := univ.map left
  b := univ.map right
  c := univ.map .inl

theorem valid : (panel l r a).Valid := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  all_goals
    intro j hj hk
    obtain ⟨x, _, rfl⟩ := mem_map.mp hj
    obtain ⟨y, _, he⟩ := mem_map.mp hk
    first | cases he | cases (Prod.mk.inj (Sum.inr.inj he)).2

def block (hl : 2 ≤ l) (hr : 2 ≤ r) (a : ℕ) : Heavy (V l r a) Unit := by
  have ha : 4 ≤ #(panel l r a).a := by simp [panel]; omega
  have hb : 4 ≤ #(panel l r a).b := by simp [panel]; omega
  exact ⟨fun _ => panel l r a, fun _ => valid, fun _ => Piece.cuts_large ha hb,
    fun _ _ he => Prod.ext (Subsingleton.elim _ _) (Piece.cuts_unique valid ha hb he)⟩

def edge : Index l r a → V l r a × V l r a
  | .inl (.inl (i, j), b, c) => (.inr (b, .inl i), .inr (c, .inr j))
  | .inl (.inr (x, k), b, c) => (.inr (b, x), .inl (some (k, c)))
  | .inr (b, x) => (.inr (b, x), .inl none)

theorem apart (i : Index l r a) : (edge i).1 ≠ (edge i).2 := by
  rcases i with ⟨⟨i, j⟩ | ⟨x, k⟩, b, c⟩ | ⟨b, x⟩ <;> simp [edge]

theorem distinct : Injective (ends ∘ edge (l := l) (r := r) (a := a)) := by
  rintro (⟨⟨i, j⟩ | ⟨x, k⟩, b, c⟩ | ⟨b, x⟩) (⟨⟨u, v⟩ | ⟨y, w⟩, d, e⟩ | ⟨d, y⟩) he
  all_goals simp [ends_eq, edge] at he ⊢
  all_goals grind

private abbrev All (l r a : ℕ) :=
  ((Fin l × Bool) × Fin r × Bool) ⊕ ((Outer l r × Bool) × Center a)

private def unpack : Index l r a ≃ All l r a where
  toFun
    | .inl (.inl (i, j), b, c) => .inl ((i, b), j, c)
    | .inl (.inr (x, k), b, c) => .inr ((x, b), some (k, c))
    | .inr (b, x) => .inr ((x, b), none)
  invFun
    | .inl ((i, b), j, c) => .inl (.inl (i, j), b, c)
    | .inr ((x, b), some (k, c)) => .inl (.inr (x, k), b, c)
    | .inr ((x, b), none) => .inr (b, x)
  left_inv := by rintro (⟨⟨_, _⟩ | ⟨_, _⟩, _, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩) <;> rfl

private def value (f : V l r a → V l r a → F2) : All l r a → F2
  | .inl (x, y) => f (left x) (right y)
  | .inr ((x, b), z) => f (.inr (b, x)) (.inl z)

theorem tally (f : V l r a → V l r a → F2) :
    total (panel l r a) f = ∑ i : Index l r a, f (edge i).1 (edge i).2 := by
  calc
    _ = ∑ i, value f i := by
      simp only [total, panel, sum_map, Fintype.sum_sum_type, Fintype.sum_prod_type, value,
        Embedding.inl_apply, add_assoc]
      rfl
    _ = ∑ i, value f (unpack i) := (unpack.sum_comp _).symm
    _ = _ := by
      apply sum_congr rfl
      rintro (⟨⟨_, _⟩ | ⟨_, _⟩, _, _⟩ | ⟨_, _⟩) _ <;> rfl

end Symp.Checks.TripartiteLatin.Unequal
