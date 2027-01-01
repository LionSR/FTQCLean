/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.LargePieces

/-!
# The small extra rectangles on heavy centers

A panel contributes one dense complete bipartite crossing graph.
The two lists of prescribed chords split those graphs evenly at
every vertex. Their overhead is the number of heavy centers, paid
only once even for many crossings.
-/

open Finset Function

namespace Symp.Checks.PairedLatin

/-- A disjoint family of rectangles and its balanced edge list. -/
structure Panels {H W : Type*} [DecidableEq H] [Fintype W] (M : Chords H W)
    (J : Type*) [Fintype J] where
  left : J → Finset H
  right : J → Finset H
  wide : ∀ i, 4 ≤ #(left i)
  tall : ∀ i, 4 ≤ #(right i)
  sides : ∀ i, Disjoint (left i) (right i)
  separate : ∀ ⦃i l⦄, i ≠ l → Disjoint (left i ∪ right i) (left l ∪ right l)
  simple : M.Simple
  tally : ∀ f : H → H → F2, (∑ i, ∑ x ∈ left i, ∑ y ∈ right i, f x y) =
    ∑ b, ∑ w, f (M.x b w) (M.y b w)

namespace Panels

open Piece

variable {V H W J : Type*} [DecidableEq H] [Fintype W] [Fintype J]
  {M : Chords H W} (B : Panels M J) (u : H ↪ V)

def panel (i : J) : Piece V := ⟨(B.left i).map u, (B.right i).map u, ∅⟩

theorem panel_valid (i : J) : (B.panel u i).Valid := by
  simp [Valid, panel, B.sides i]

theorem left_large (i : J) : 4 ≤ #((B.panel u i).a) := by
  simpa only [panel, card_map] using B.wide i

theorem right_large (i : J) : 4 ≤ #((B.panel u i).b) := by
  simpa only [panel, card_map] using B.tall i

theorem panel_price [Fintype H] : ∑ i, (B.panel u i).price ≤ Fintype.card H := by
  have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint (fun i => B.left i ∪ B.right i) :=
    fun _ _ _ _ h => B.separate h
  have hh := card_le_univ (univ.biUnion fun i => B.left i ∪ B.right i)
  rw [card_biUnion hd] at hh
  simpa only [panel, price, card_map, card_empty, add_zero,
    card_union_of_disjoint (B.sides _)] using hh

variable [DecidableEq V]

theorem cut_panel (i : J) (a : Fin 3) :
    (B.panel u i).cuts a ⊆ (B.left i ∪ B.right i).map u := by
  apply (cut_inside _ _).trans
  simp [panel, map_union]

theorem panel_inj : Injective (fun p : J × Fin 3 => (B.panel u p.1).cuts p.2) := by
  rintro ⟨i, a⟩ ⟨l, b⟩ he
  change (B.panel u i).cuts a = (B.panel u l).cuts b at he
  have hi : i = l := by
    by_contra hn
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide)
      (cuts_large (B.left_large u i) (B.right_large u i) a))
    have hx' := B.cut_panel u i a hx
    rw [he] at hx
    have hd : Disjoint ((B.left i ∪ B.right i).map u) ((B.left l ∪ B.right l).map u) := by
      simpa using B.separate hn
    exact disjoint_left.mp hd hx' (B.cut_panel u l b hx)
  subst l
  exact Prod.ext rfl (cuts_unique (B.panel_valid u i) (B.left_large u i) (B.right_large u i) he)

theorem panel_sign (j k : V) :
    ∑ i, (B.panel u i).sign j k =
      ∑ b, ∑ w, edgeSign j k (u (M.x b w), u (M.y b w)) := by
  simp only [panel, sign, wedge_empty, add_zero, wedge_map]
  exact B.tally fun x y => edgeSign j k (u x, u y)

end Panels

end Symp.Checks.PairedLatin
