/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.LargePieces

/-!
# Panels with odd-degree vertices

New construction for the fourth-root term. Each extra panel
is a complete multipartite graph on at most three classes. Its
edges are served by triangles, either internally or on the
two sides of a Latin square. A degree imbalance of one is allowed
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

/-- A triangle contributes each of its three edges once. -/
def corners {V : Type*} (t : Trio V) (f : V → V → F2) :=
  ∑ i, f (sides t i).1 (sides t i).2

/-- Each panel edge occurs either in the two lists, or at
one of the internal triangles. These triangles encode more
logical qubits without increasing the check count. -/
structure Layout {H X W : Type*} [DecidableEq H] [DecidableEq X] [Fintype W]
    (M : Pairs H X W) (J R : Type*) [Fintype J] [Fintype R] where
  blocks : Heavy (Hub H X) J
  extra : R → Trio (Hub H X)
  two : ∀ r i, #(ends (sides (extra r) i)) = 2
  simple : Injective (fun ri : R × Fin 3 => ends (sides (extra ri.1) ri.2))
  apart : ∀ r i b w, ends (sides (extra r) i) ≠ ends (M.x b w, M.y b w)
  tally : ∀ f, (∑ i, total (blocks.sites i) f) =
    (∑ b, ∑ w, f (M.x b w) (M.y b w)) + ∑ r, corners (extra r) f

variable {H X W U J R : Type*} [DecidableEq H] [DecidableEq X] [Fintype W] [Fintype U]
  [Fintype J] [Fintype R] {M : Pairs H X W}

/-- Special case with no additional triangles. -/
def Layout.basic (B : Heavy (Hub H X) J) (ht : ∀ f,
    (∑ i, total (B.sites i) f) = ∑ b, ∑ w, f (M.x b w) (M.y b w)) : Layout M J Empty where
  blocks := B
  extra := Empty.elim
  two := by intro r; cases r
  simple := by rintro ⟨r, _⟩; cases r
  apart := by intro r; cases r
  tally f := by simp [ht]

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

def Layout.reindex (L : Layout M J R) (e : U ≃ W) : Layout (M.reindex e) J R where
  blocks := L.blocks
  extra := L.extra
  two := L.two
  simple := L.simple
  apart r i b w := L.apart r i b (e w)
  tally f := by
    rw [L.tally, add_left_inj]
    exact sum_congr rfl fun _ _ => (Fintype.sum_equiv e _ _ fun _ => rfl).symm

def Layout.price (L : Layout M J R) := ∑ j, (L.blocks.sites j).price

end Symp.Checks.TripartiteLatin
