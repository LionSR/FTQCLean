/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Addresses
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Edges
import Mathlib.Tactic.Ring

/-!
# The sparse sites of a paired Latin construction

The three large groups of rows are the two axes of the board
and the symbols. Off-diagonal cells become triangles, and every
deleted diagonal position becomes a double. The missing symbols
supply the remaining doubles, triangles and stars. At `u` centers
there are `4u` doubles and only `u` stars.
-/

open Finset

namespace Symp.Checks.PairedLatin

abbrev Vertex (H D W : Type*) := (Bool × Track (H ⊕ D) W) ⊕ Symbol H D

abbrev Double (P W : Type*) := (P ⊕ W) ⊕ Bool × P

abbrev Triangle (P W : Type*) [Fintype P] [Fintype W] [DecidableEq P] [DecidableEq W] :=
  ↥(board P W) ⊕ Bool × (P ⊕ W)

/-- The target edge inventory. The first two summands are the
crossings at a single common site. The other two are star and
extra-rectangle crossings. -/
abbrev Inventory (H D W : Type*) :=
  (Track (H ⊕ D) W × Track (H ⊕ D) W) ⊕
  ((Bool × Track (H ⊕ D) W) × Symbol H D) ⊕
  (Bool × (H ⊕ D)) ⊕ Bool × W

variable {H D W : Type*}

def axis (b : Bool) (i : Track (H ⊕ D) W) : Vertex H D W := .inl (b, i)

def mark (z : Symbol H D) : Vertex H D W := .inr z

/-- The embedding of the heavy centers in the row register. -/
def anchor : H ↪ Vertex H D W where
  toFun h := mark (center (.inl h))
  inj' := by intro x y; simp [mark, center]

variable [DecidableEq H] [DecidableEq D] [DecidableEq W] [Fintype H] [Fintype D] [Fintype W]
  {M : Chords H W}

namespace Filling

variable (F : Filling M D)

/-- The double sites on the deleted diagonal and on the two
outer parts of the board. -/
def doubles : Double (H ⊕ D) W → Vertex H D W × Vertex H D W
  | .inl (.inl p) => (axis false (inner p), axis true (inner p))
  | .inl (.inr w) => (axis false (patch w), axis true (patch w))
  | .inr (false, p) => (axis false (outer p), mark (lastLeaf p))
  | .inr (true, p) => (axis true (outer (F.τ p)), mark (firstLeaf p))

/-- The two leaves of a star carry the same Pauli letter. -/
def stars (p : H ⊕ D) : Trio (Vertex H D W) :=
  (mark (center p), mark (firstLeaf p), mark (lastLeaf (F.mate p)))

/-- Exactly the three different letters at a triangle. -/
noncomputable def triangles : Triangle (H ⊕ D) W → Trio (Vertex H D W)
  | .inl e => (axis false e.val.1, axis true e.val.2, mark (F.value e))
  | .inr (false, .inl p) => (axis false (inner p), mark (center p), mark (firstLeaf p))
  | .inr (true, .inl p) =>
    (axis true (inner (F.shift p)), mark (center p), mark (lastLeaf (F.mate p)))
  | .inr (b, .inr w) => (axis b (patch w), anchor (M.x b w), anchor (M.y b w))

def required : Inventory H D W → Vertex H D W × Vertex H D W
  | .inl (i, j) => (axis false i, axis true j)
  | .inr (.inl ((b, i), z)) => (axis b i, mark z)
  | .inr (.inr (.inl (b, p))) => ray (F.stars p) b
  | .inr (.inr (.inr (b, w))) => (anchor (M.x b w), anchor (M.y b w))

end Filling

section Counts

variable {u : ℕ} (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u)

omit [DecidableEq H] [DecidableEq D] [DecidableEq W] in
theorem double_count (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u) :
    Fintype.card (Double (H ⊕ D) W) = 4 * u := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hp, hw]
  omega

include hp hw in
theorem triangle_count :
    Fintype.card (Triangle (H ⊕ D) W) = 9 * u ^ 2 + 2 * u := by
  have hh := size hp hw
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sum (α := H ⊕ D) (β := W), hp, hw]
  omega

omit [DecidableEq H] [DecidableEq D] [DecidableEq W] in
theorem vertex_count (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u) :
    Fintype.card (Vertex H D W) = 9 * u + 1 := by
  simp only [Vertex, Track, Symbol, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_option] at hp ⊢
  omega

include hp hw in
theorem inventory_count :
    Fintype.card (Inventory H D W) =
      Fintype.card (Double (H ⊕ D) W ⊕ Triangle (H ⊕ D) W × Fin 3) := by
  conv_rhs => rw [Fintype.card_sum, double_count hp hw, Fintype.card_prod,
    triangle_count hp hw, Fintype.card_fin]
  have hs : Fintype.card (Symbol H D) = 3 * u + 1 := by
    simp only [Symbol, Fintype.card_option, Fintype.card_sum] at hp ⊢
    omega
  have ht : Fintype.card (Track (H ⊕ D) W) = 3 * u := by
    simp only [Track, Fintype.card_sum] at hp ⊢
    omega
  rw [Fintype.card_sum, Fintype.card_prod, ht, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_bool, hs, ht, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_bool, hp, hw]
  ring

end Counts

end Symp.Checks.PairedLatin
