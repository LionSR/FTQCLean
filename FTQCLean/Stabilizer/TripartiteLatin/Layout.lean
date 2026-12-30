/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PairedLatin.LargePieces

/-!
# Panels with odd-degree vertices

New construction for the fourth-root term. Each extra panel
is a complete multipartite graph on at most three classes. Its
edges have to be served by triangles, split between the two
sides of a Latin square. A degree imbalance of one is allowed
at vertices that also occur in a two-check site on one side.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin

open PairedLatin

/-- Heavy centers and two equal groups of extra endpoints. -/
abbrev Hub (H X : Type*) := H ⊕ Bool × X

/-- One additional omission on side `b` for its own endpoints. -/
def bias {H X : Type*} (b : Bool) : Hub H X → ℕ
  | .inl _ => 0
  | .inr (s, _) => if b = s then 1 else 0

/-- Two lists of distinct edges. At each vertex their counts
agree after including the appropriate extra endpoint. -/
structure Pairs (H X W : Type*) [DecidableEq H] [DecidableEq X] [Fintype W] where
  x : Bool → W → Hub H X
  y : Bool → W → Hub H X
  apart : ∀ b w, x b w ≠ y b w
  simple : Injective (fun i : Bool × W => ends (x i.1 i.2, y i.1 i.2))
  balance : ∀ v, #(univ.filter fun w => v ∈ ends (x false w, y false w)) + bias false v =
    #(univ.filter fun w => v ∈ ends (x true w, y true w)) + bias true v

/-- Evaluate an edge weight on all three pairs of classes. -/
def total {V : Type*} (p : Piece V) (f : V → V → F2) :=
  (∑ i ∈ p.a, ∑ j ∈ p.b, f i j) + (∑ i ∈ p.a, ∑ j ∈ p.c, f i j) +
    ∑ i ∈ p.b, ∑ j ∈ p.c, f i j

/-- Realization of the edge lists on sites with large labels. -/
structure Layout {H X W : Type*} [DecidableEq H] [DecidableEq X] [Fintype W]
    (M : Pairs H X W) (J : Type*) [Fintype J] where
  blocks : Heavy (Hub H X) J
  tally : ∀ f, (∑ i, total (blocks.sites i) f) = ∑ b, ∑ w, f (M.x b w) (M.y b w)

variable {H X W U J : Type*} [DecidableEq H] [DecidableEq X] [Fintype W] [Fintype U]
  [Fintype J] {M : Pairs H X W}

/-- The numbering of the two edge lists is immaterial. -/
def Pairs.reindex (M : Pairs H X W) (e : U ≃ W) : Pairs H X U where
  x b u := M.x b (e u)
  y b u := M.y b (e u)
  apart b u := M.apart b (e u)
  simple := fun i j he => (Equiv.prodCongr (Equiv.refl Bool) e).injective
    (M.simple (a₁ := (i.1, e i.2)) (a₂ := (j.1, e j.2)) he)
  balance v := by
    have h (b : Bool) :
        #(univ.filter fun u => v ∈ ends (M.x b (e u), M.y b (e u))) =
        #(univ.filter fun w => v ∈ ends (M.x b w, M.y b w)) := by
      rw [card_filter, card_filter]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h, h, M.balance]

def Layout.reindex (L : Layout M J) (e : U ≃ W) : Layout (M.reindex e) J where
  blocks := L.blocks
  tally f := by
    rw [L.tally]
    exact sum_congr rfl fun _ _ => (Fintype.sum_equiv e _ _ fun _ => rfl).symm

def Layout.price (L : Layout M J) := ∑ j, (L.blocks.sites j).price

end Symp.Checks.TripartiteLatin
