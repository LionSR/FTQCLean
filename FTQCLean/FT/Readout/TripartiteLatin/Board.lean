/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Booking
import FTQCLean.FT.Readout.PairedLatin.MainWindow
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Code

/-!
# The common site and the grid

At a filled cell, the row acts before the column and the
symbol acts last. The same two early slots serve a double
at an empty diagonal position.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

open PairedLatin (second second_bound finalSlot)

open PairedLatin (Ready ready_edge ready_triangle ready_star)

namespace Numbering

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}
  (N : Numbering H X D J n ρ) (F : Filling M) (L : Layout M J R)
  (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ n)

theorem root :
    Ready (N.booking F L ht) (.inr none) (common (H := H) (D := D) (ρ := ρ) (X := X)) := by
  refine ⟨N.rank, fun j _ => ⟨?_, Nat.lt_succ_of_le (N.rank_le _)⟩, fun _ _ _ _ h => h⟩
  rcases j with ⟨_ | _, x⟩ | z
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem grid_left (x y : Index H X D) :
    (N.booking F L ht).offer (line false x) (grid x y) (PairedLatin.first n (N.x x) (N.x y)) :=
  Or.inr (Or.inr (Or.inl ⟨y, rfl, rfl⟩))

theorem grid_right (x y : Index H X D) :
    (N.booking F L ht).offer (line true y) (grid x y) (second n (N.x x) (N.x y)) :=
  Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩))

theorem diag_ready (p : Outer H X D ⊕ (H ⊕ D)) :
    Ready (N.booking F L ht) (diag p) (singleEdge (F.doubles (.inl p))) := by
  have hi := N.x_lt (.inr p)
  have hh := second_bound (by omega : 4 ≤ n) hi hi
  have hd : F.doubles (.inl p) = (line false (.inr p), line true (.inr p)) := by
    cases p <;> rfl
  rw [hd, ← grid_diag]
  apply ready_edge
  refine OrderedBooking.pair (N.grid_left F L ht _ _) (N.grid_right F L ht _ _)
    ?_ hh.2.2.2 (by omega)
  change N.x (.inr p) < n + N.x (.inr p)
  omega

theorem cell_ready (e : ↥(board (Outer H X D) (H ⊕ D))) :
    Ready (N.booking F L ht) (cell e) (triangle (F.triangles (.inl e))) := by
  have ha := N.grid_left F L ht e.val.1 e.val.2
  have hb := N.grid_right F L ht e.val.1 e.val.2
  rw [grid_cell] at ha hb
  have hc : (N.booking F L ht).offer (symbol (F.value e)) (cell e)
      (finalSlot n (N.z (F.value e)) (N.x e.val.1)) :=
    Or.inr (Or.inr ⟨e, rfl, rfl, rfl⟩)
  have hi := N.x_lt e.val.1
  have hj := N.x_lt e.val.2
  have h₂ := second_bound (by omega : 4 ≤ n) hi hj
  have hz := N.last_bound (F.value e) e.val.1
  apply ready_triangle
  refine OrderedBooking.triple ha hb hc ?_ ?_ h₂.2.2.2 (by omega) (by omega)
  · change N.x e.val.1 < n + N.x e.val.2
    omega
  change n + N.x e.val.2 < 2 * n + N.z (F.value e)
  omega

end Numbering

end PauliReadout.TripartiteLatin
