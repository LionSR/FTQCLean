/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Board

/-!
# Eight slots for short contacts with the symbols

The extra endpoints use the same early reservation as the
ordinary doubles. The next slots handle the two triangles
and the last three order the rows of a star.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

open PairedLatin (Ready ready_edge ready_triangle ready_star)

namespace Numbering

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}
  (N : Numbering H X D J n ρ) (F : Filling M) (L : Layout M J R)
  (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ n)

def sideTime (b : Bool) (x : Index H X D) :=
  if b then n - 2 else N.x x + 1

omit [DecidableEq H] [DecidableEq D] [DecidableEq X]
    [Fintype R] in
theorem side_end (b : Bool) (x : Index H X D) : N.sideTime b x < n + 2 := by
  have := N.x_lt x
  unfold sideTime
  split <;> omega

theorem side_rank (b : Bool) (x : Index H X D) (z : Alphabet H X D ρ) :
    (N.booking F L ht).rank (line b x) < (N.booking F L ht).rank (symbol z) := by
  have := N.x_lt x
  simp only [booking]
  cases b <;> simp only [line, symbol, rank] <;> omega

theorem side_offer (b : Bool) (x : Index H X D) {i : Site H X D J R ρ}
    (hi : i = lateral F b x) :
    (N.booking F L ht).offer (line b x) i (N.sideTime b x) := by
  cases b <;> exact Or.inr (Or.inl ⟨hi, rfl⟩)

theorem short_offer (z : Alphabet H X D ρ) (r : ℕ) (hr : r < 8) {i : Site H X D J R ρ}
    (hi : i = short F z r) :
    (N.booking F L ht).offer (symbol z) i (n + 2 + r) :=
  Or.inl (Or.inl ⟨r, hr, hi, rfl⟩)

theorem flank_ready (b : Bool) (p : H ⊕ D) :
    Ready (N.booking F L ht) (flank b p) (singleEdge (F.doubles (.inr (b, .inl p)))) := by
  cases b
  · apply ready_edge
    refine OrderedBooking.pair
      (N.side_offer F L ht false (first p) rfl)
      (N.short_offer F L ht (back p) 0 (by decide) rfl)
      (N.side_rank F L ht _ _ _) (N.side_end _ _) (by omega)
  apply ready_edge
  exact OrderedBooking.pair
    (N.side_offer F L ht true (first (F.τ p)) (by
      change flank true p = flank true (F.τ.symm (F.τ p))
      rw [Equiv.symm_apply_apply]))
    (N.short_offer F L ht (front p) 0 (by decide) rfl)
    (N.side_rank F L ht _ _ _) (N.side_end _ _) (by omega)

theorem corner_ready (b : Bool) (p : H ⊕ D) :
    Ready (N.booking F L ht) (corner b p) (triangle (F.triangles (.inr (b, .inl p)))) := by
  cases b
  · apply ready_triangle
    refine OrderedBooking.triple
      (N.side_offer F L ht false (middle p) rfl)
      (N.short_offer F L ht (pivot p) 1 (by decide) (by rw [short_center]; rfl))
      (N.short_offer F L ht (front p) 2 (by decide) rfl)
      (N.side_rank F L ht _ _ _) ?_ (by have := N.side_end false (middle p); omega)
      (by omega) (by omega)
    simp only [booking]
    simp only [rank, symbol]
    have := N.pivot_first p p
    omega
  apply ready_triangle
  refine OrderedBooking.triple
    (N.side_offer F L ht true (middle (F.shift p)) ?_)
    (N.short_offer F L ht (pivot p) 3 (by decide) (by rw [short_center]; rfl))
    (N.short_offer F L ht (back (F.mate p)) 4 (by decide) ?_)
    (N.side_rank F L ht _ _ _) ?_ (by have := N.side_end true (middle (F.shift p)); omega)
    (by omega) (by omega)
  · change corner true p = corner true (F.shift.symm (F.shift p))
    rw [Equiv.symm_apply_apply]
  · simp [short, back]
  simp only [booking]
  simp only [rank, symbol]
  have := N.pivot_first p p
  have := N.first_last p (F.mate p)
  omega

theorem fork_ready (p : H ⊕ D) :
    Ready (N.booking F L ht) (fork p) (Piece.star (F.stars p)) := by
  apply ready_star
  refine OrderedBooking.triple
    (N.short_offer F L ht (pivot p) 5 (by decide) (by rw [short_center]; rfl))
    (N.short_offer F L ht (front p) 6 (by decide) rfl)
    (N.short_offer F L ht (back (F.mate p)) 7 (by decide) (by simp [short, back]))
    ?_ ?_ (by omega) (by omega) (by omega)
  all_goals
    simp only [booking]
    simp only [rank, symbol]
    have := N.pivot_first p p
    have := N.first_last p (F.mate p)
    omega

theorem spare_ready (b : Bool) (x : X) :
    Ready (N.booking F L ht) (spare b x) (singleEdge (F.doubles (.inr (b, .inr x)))) := by
  have h : F.doubles (.inr (b, .inr x)) =
      (line b (outer (.inr x)), anchor (.inr (b, x))) := by cases b <;> rfl
  rw [h]
  apply ready_edge
  exact OrderedBooking.pair
    (N.side_offer F L ht b (outer (.inr x)) rfl)
    (N.short_offer F L ht (hub (.inr (b, x))) 0 (by decide) rfl)
    (N.side_rank F L ht _ _ _) (N.side_end _ _) (by omega)

end Numbering

end PauliReadout.TripartiteLatin
