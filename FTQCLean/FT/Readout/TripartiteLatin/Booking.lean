/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.OrderedBooking
import FTQCLean.FT.Readout.TripartiteLatin.Symbols
import FTQCLean.FT.Readout.TripartiteLatin.Neighbors

/-!
# Combining the disjoint reservations

Eight short slots, three neighbor windows and one panel
window all fit inside the second-axis sweep.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

namespace Numbering

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}
  (N : Numbering H X D J n ρ) (F : Filling M) (L : Layout M J R)

def reserved (z : Alphabet H X D ρ) (i : Site H X D J R ρ) (t : ℕ) : Prop :=
  (∃ r < 8, i = short F z r ∧ t = n + 2 + r) ∨
    N.viaEdge L z i t ∨ N.viaPanel z i t

theorem reserved_end (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ n)
    {z : Alphabet H X D ρ} {i : Site H X D J R ρ} {t : ℕ}
    (hi : N.reserved F L z i t) : t < 2 * n := by
  rcases hi with ⟨r, hr, _, rfl⟩ | h | h
  · omega
  · have := N.edge_bounds L h
    omega
  have := N.panel_bounds h
  omega

theorem reserved_exclusive {z : Alphabet H X D ρ} {i k : Site H X D J R ρ} {t : ℕ}
    (hi : N.reserved F L z i t) (hk : N.reserved F L z k t) : i = k := by
  rcases hi with ⟨r, hr, rfl, ht⟩ | ha | hb <;>
    rcases hk with ⟨s, hs, rfl, he⟩ | hc | hd
  · rw [show r = s by omega]
  · have := N.edge_bounds L hc
    omega
  · have := N.panel_bounds hd
    omega
  · have := N.edge_bounds L ha
    omega
  · exact N.edge_exclusive L ha hc
  · have := N.edge_bounds L ha
    have := N.panel_bounds hd
    omega
  · have := N.panel_bounds hb
    omega
  · have := N.panel_bounds hb
    have := N.edge_bounds L hc
    omega
  exact N.panel_exclusive hb hd

def reserve : Row H X D ρ → Site H X D J R ρ → ℕ → Prop
  | .inl (false, x) => N.left F x
  | .inl (true, x) => N.right F x
  | .inr z => fun i t => N.reserved F L z i t ∨ N.late F z i t

def booking (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ n) :
    OrderedBooking (Row H X D ρ) (Site H X D J R ρ) (3 * n + 2 * ρ + 1) where
  rank := N.rank
  unique := N.rank_inj
  offer := N.reserve F L
  exclusive := by
    rintro (⟨_ | _, x⟩ | z) i k t hi hk
    · exact N.left_exclusive F hi hk
    · exact N.right_exclusive F (by omega) hi hk
    change N.reserved F L z i t ∨ N.late F z i t at hi
    change N.reserved F L z k t ∨ N.late F z k t at hk
    rcases hi with hi | hi <;> rcases hk with hk | hk
    · exact N.reserved_exclusive F L hi hk
    · exact (not_lt.mpr (N.late_start F hk) (N.reserved_end F L ht hi)).elim
    · exact (not_lt.mpr (N.late_start F hi) (N.reserved_end F L ht hk)).elim
    exact N.late_exclusive F hi hk

end Numbering

end PauliReadout.TripartiteLatin
