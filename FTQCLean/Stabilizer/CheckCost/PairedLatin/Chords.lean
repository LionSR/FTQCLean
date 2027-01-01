/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Board

/-!
# Balancing the omitted symbols

Reserve two centers at each position in the third part of the
board. Each center must be reserved equally often on each side.
In the check construction the two centers at each such position
will become the ends of a locally anticommuting pair.
-/

open Finset BipartiteEdgeColoring

namespace Symp.Checks.PairedLatin

/-- Endpoint data, with equal multiplicity on the two sides. -/
structure Chords (H W : Type*) [DecidableEq H] [Fintype W] where
  x : Bool → W → H
  y : Bool → W → H
  apart : ∀ b w, x b w ≠ y b w
  balance : ∀ h, #(univ.filter fun w => h ∈ ({x false w, y false w} : Finset H)) =
    #(univ.filter fun w => h ∈ ({x true w, y true w} : Finset H))

namespace Chords

variable {H D W : Type*} [DecidableEq H] [Fintype W] (M : Chords H W)

/-- Number of appearances of a center on one side. -/
def count (b : Bool) (h : H) :=
  #(univ.filter fun w => h ∈ ({M.x b w, M.y b w} : Finset H))

variable [DecidableEq D] [DecidableEq W]

/-- The additional symbol is never missing. Each heavy center is
absent once in the middle part and at its designated positions. -/
def omitAt (D : Type*) [DecidableEq D] (b : Bool) :
    Option H → Finset (Track (H ⊕ D) W)
  | none => ∅
  | some h =>
    insert (inner (.inl h)) ((univ.filter fun w =>
      h ∈ ({M.x b w, M.y b w} : Finset H)).map patch)

theorem omit_size (b : Bool) (h : H) :
    #(M.omitAt D b (some h)) = M.count b h + 1 := by
  rw [omitAt, card_insert_of_notMem (by simp [inner, patch]), card_map]
  rfl

theorem omit_balance (z : Option H) :
    #(M.omitAt D false z) = #(M.omitAt D true z) := by
  cases z
  · rfl
  rw [omit_size, omit_size, count, count, M.balance]

theorem omit_bound (b : Bool) (z : Option H) :
    #(M.omitAt D b z) ≤ Fintype.card W + 1 := by
  cases z
  · simp [omitAt]
  rw [omit_size]
  exact Nat.add_le_add_right (card_le_univ _) 1

@[simp] theorem outer_mem (b : Bool) (z : Option H) (p : H ⊕ D) :
    outer p ∉ M.omitAt D b z := by cases z <;> simp [outer, inner, patch, omitAt]

@[simp] theorem inner_mem (b : Bool) (z : Option H) (p : H ⊕ D) :
    inner p ∈ M.omitAt D b z ↔ ∃ h, z = some h ∧ p = .inl h := by
  cases z <;> simp [inner, patch, omitAt]

@[simp] theorem patch_mem (b : Bool) (z : Option H) (w : W) :
    patch w ∈ M.omitAt D b z ↔ z = some (M.x b w) ∨ z = some (M.y b w) := by
  cases z <;> simp [inner, patch, omitAt, eq_comm]

variable [Fintype H]

theorem patch_missing (b : Bool) (w : W) :
    #(univ.filter fun z => patch w ∈ M.omitAt D b z) = 2 := by
  have he : (univ.filter fun z => patch w ∈ M.omitAt D b z) =
      {some (M.x b w), some (M.y b w)} := by ext; simp
  rw [he, card_pair]
  exact fun h => M.apart b w (Option.some.inj h)

end Chords

end Symp.Checks.PairedLatin
