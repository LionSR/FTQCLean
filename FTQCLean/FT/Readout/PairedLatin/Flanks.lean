/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.MainWindow

/-!
# Eight slots for the outer and inner flanks and stars

Each axis has already reserved one extra tick per row. The two
permutations in the second axis recover the correct partners.
The symbols take these sites in parallel with work on the second
axis at other data sites.
-/

open Finset Symp.Checks.PairedLatin Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.PairedLatin.Numbering

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J] {M : Chords H W} {u : ℕ}
  (N : Numbering H D W u) (F : Filling M D) (P : Panels M J) (hu : 10 ≤ u)

def sideTime (b : Bool) (x : Track (H ⊕ D) W) :=
  if b then 3 * u - 2 else N.x x + 1

omit [DecidableEq H] [DecidableEq D] [DecidableEq W] [Fintype H] [Fintype D] [Fintype W]
    [Fintype J] in
theorem side_end (b : Bool) (x : Track (H ⊕ D) W) : N.sideTime b x < 3 * u + 2 := by
  have := N.x_lt x
  unfold sideTime
  split <;> omega

theorem side_rank (b : Bool) (x : Track (H ⊕ D) W) (z : Symbol H D) :
    (N.booking F P hu).rank (axis b x) < (N.booking F P hu).rank (mark z) := by
  have := N.x_lt x
  simp only [booking]
  cases b <;> simp only [axis, mark, rank] <;> omega

theorem side_offer (b : Bool) (x : Track (H ⊕ D) W) {i : Site H D W J}
    (hi : i = lateral F b x) :
    (N.booking F P hu).offer (axis b x) i (N.sideTime b x) := by
  cases b <;> exact Or.inr (Or.inl ⟨hi, rfl⟩)

theorem short_offer (z : Symbol H D) (r : ℕ) (hr : r < 8) {i : Site H D W J}
    (hi : i = short F z r) :
    (N.booking F P hu).offer (mark z) i (3 * u + 2 + r) :=
  Or.inl (Or.inl ⟨r, hr, hi, rfl⟩)

theorem flank_ready (b : Bool) (p : H ⊕ D) :
    Ready (N.booking F P hu) (flank b p) (singleEdge (F.doubles (.inr (b, p)))) := by
  cases b
  · apply ready_edge
    refine OrderedBooking.pair
      (N.side_offer F P hu false (outer p) rfl)
      (N.short_offer F P hu (lastLeaf p) 0 (by decide) rfl)
      (N.side_rank F P hu _ _ _) (N.side_end _ _) (by omega)
  apply ready_edge
  exact OrderedBooking.pair
    (N.side_offer F P hu true (outer (F.τ p)) (by
      change flank true p = flank true (F.τ.symm (F.τ p))
      rw [Equiv.symm_apply_apply]))
    (N.short_offer F P hu (firstLeaf p) 0 (by decide) rfl)
    (N.side_rank F P hu _ _ _) (N.side_end _ _) (by omega)

theorem corner_ready (b : Bool) (p : H ⊕ D) :
    Ready (N.booking F P hu) (corner b p) (triangle (F.triangles (.inr (b, .inl p)))) := by
  have hp := N.y_lt p
  cases b
  · apply ready_triangle
    refine OrderedBooking.triple
      (N.side_offer F P hu false (inner p) rfl)
      (N.short_offer F P hu (center p) 1 (by decide) (by rw [short_center]; rfl))
      (N.short_offer F P hu (firstLeaf p) 2 (by decide) rfl)
      (N.side_rank F P hu _ _ _) ?_ (by have := N.side_end false (inner p); omega)
      (by omega) (by omega)
    simp only [booking]
    simp only [rank, mark, symbol_center, symbol_first]
    omega
  apply ready_triangle
  refine OrderedBooking.triple
    (N.side_offer F P hu true (inner (F.shift p)) ?_)
    (N.short_offer F P hu (center p) 3 (by decide) (by rw [short_center]; rfl))
    (N.short_offer F P hu (lastLeaf (F.mate p)) 4 (by decide) ?_)
    (N.side_rank F P hu _ _ _) ?_ (by have := N.side_end true (inner (F.shift p)); omega)
    (by omega) (by omega)
  · change corner true p = corner true (F.shift.symm (F.shift p))
    rw [Equiv.symm_apply_apply]
  · simp [short, lastLeaf]
  simp only [booking]
  simp only [rank, mark, symbol_center, symbol_last]
  omega

theorem fork_ready (p : H ⊕ D) :
    Ready (N.booking F P hu) (fork p) (Piece.star (F.stars p)) := by
  apply ready_star
  refine OrderedBooking.triple
    (N.short_offer F P hu (center p) 5 (by decide) (by rw [short_center]; rfl))
    (N.short_offer F P hu (firstLeaf p) 6 (by decide) rfl)
    (N.short_offer F P hu (lastLeaf (F.mate p)) 7 (by decide) (by simp [short, lastLeaf]))
    ?_ ?_ (by omega) (by omega) (by omega)
  all_goals
    have := N.y_lt p
    simp only [booking]
    simp only [rank, mark, symbol_center, symbol_first, symbol_last]
    omega

end PauliReadout.PairedLatin.Numbering
