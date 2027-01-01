/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Booking
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Code

/-!
# The common site, filled cells and diagonal doubles

All rows use their rank as their tick on the common site. The
overlap of the first two windows is harmless even at deleted
diagonal positions. The symbol follows both axes on a filled cell.
-/

open Finset Symp.Checks.PairedLatin Symp.Checks.PairedLatin.Piece

namespace PauliReadout.PairedLatin

variable {V I : Type*} {d : ℕ}

/-- Every participating row of a piece can take its reservation. -/
def Ready (B : OrderedBooking V I d) (i : I) (p : Piece V) :=
  B.Ready i (fun v => v ∈ p.a ∨ v ∈ p.b ∨ v ∈ p.c)

variable {B : OrderedBooking V I d} {i : I} {a b c : V}

theorem ready_edge (h : B.Ready i (fun j => j = a ∨ j = b)) :
    Ready B i (singleEdge (a, b)) := by simpa [Ready, singleEdge]

theorem ready_triangle (h : B.Ready i (fun j => j = a ∨ j = b ∨ j = c)) :
    Ready B i (triangle (a, b, c)) := by simpa [Ready, triangle]

theorem ready_star [DecidableEq V] (h : B.Ready i (fun j => j = a ∨ j = b ∨ j = c)) :
    Ready B i (Piece.star (a, b, c)) := by simpa [Ready, Piece.star, leaves, ends]

set_option synthInstance.maxSize 512

namespace Numbering

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J] {M : Chords H W} {u : ℕ}
  (N : Numbering H D W u) (F : Filling M D) (P : Panels M J) (hu : 10 ≤ u)

theorem root :
    Ready (N.booking F P hu) (.inr none) (common (H := H) (D := D) (W := W)) := by
  refine ⟨N.rank, fun j _ => ⟨?_, Nat.lt_succ_of_le (N.rank_le _)⟩, fun _ _ _ _ h => h⟩
  rcases j with ⟨_ | _, x⟩ | z
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem grid_left (x y : Track (H ⊕ D) W) :
    (N.booking F P hu).offer (axis false x) (grid x y) (first (3 * u) (N.x x) (N.x y)) :=
  Or.inr (Or.inr ⟨y, rfl, rfl⟩)

theorem grid_right (x y : Track (H ⊕ D) W) :
    (N.booking F P hu).offer (axis true y) (grid x y) (second (3 * u) (N.x x) (N.x y)) :=
  Or.inr (Or.inr ⟨x, rfl, rfl⟩)

theorem diag_ready (p : (H ⊕ D) ⊕ W) :
    Ready (N.booking F P hu) (diag p) (singleEdge (F.doubles (.inl p))) := by
  have hi := N.x_lt (.inr p)
  have hh := second_bound (by omega : 4 ≤ 3 * u) hi hi
  have hd : F.doubles (.inl p) = (axis false (.inr p), axis true (.inr p)) := by
    cases p <;> rfl
  rw [hd, ← grid_diag]
  apply ready_edge
  refine OrderedBooking.pair (N.grid_left F P hu _ _) (N.grid_right F P hu _ _)
    ?_ hh.2.2.2 (by omega)
  change N.x (.inr p) < 3 * u + N.x (.inr p)
  omega

theorem cell_ready (e : ↥(board (H ⊕ D) W)) :
    Ready (N.booking F P hu) (cell e) (triangle (F.triangles (.inl e))) := by
  have ha := N.grid_left F P hu e.val.1 e.val.2
  have hb := N.grid_right F P hu e.val.1 e.val.2
  rw [grid_cell] at ha hb
  have hc : (N.booking F P hu).offer (mark (F.value e)) (cell e)
      (finalSlot (3 * u) (N.symbol (F.value e)) (N.x e.val.1)) :=
    Or.inr (Or.inr ⟨e, rfl, rfl, rfl⟩)
  have hi := N.x_lt e.val.1
  have hj := N.x_lt e.val.2
  have ht := second_bound (by omega : 4 ≤ 3 * u) hi hj
  have hz := final_bound (N.symbol_le (F.value e)) hi
  apply ready_triangle
  refine OrderedBooking.triple ha hb hc ?_ ?_ ht.2.2.2 (by omega) (by omega)
  · change N.x e.val.1 < 3 * u + N.x e.val.2
    omega
  change 3 * u + N.x e.val.2 < 6 * u + N.symbol (F.value e)
  omega

end Numbering

end PauliReadout.PairedLatin
