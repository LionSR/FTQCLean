/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.OrderedBooking
import FTQCLean.FT.Readout.PairedLatin.SymbolSlots

/-!
# Exclusive reservations for all the rows

The middle window of each symbol control is free during the
second axis sweep. The first eight slots there handle low-degree
sites, and two disjoint ranges handle the patches and panels.
No additional control wires are needed.
-/

open Finset Symp.Checks.PairedLatin

namespace PauliReadout.PairedLatin.Numbering

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J] {M : Chords H W} {u : ℕ}
  (N : Numbering H D W u) (F : Filling M D) (P : Panels M J)

omit [Fintype J] in
theorem patch_bounds {z : Symbol H D} {i : Site H D W J} {t : ℕ} (hi : N.viaPatch M z i t) :
    3 * u + 10 ≤ t ∧ t < 3 * u + 10 + u := by
  obtain ⟨_, k, _, rfl, _⟩ := hi
  have := N.y_lt (.inl k)
  unfold patchTime
  omega

theorem panel_bounds {z : Symbol H D} {i : Site H D W J} {t : ℕ} (hi : N.viaPanel P z i t) :
    3 * u + 10 + u ≤ t ∧ t < 3 * u + 10 + 2 * u := by
  obtain ⟨h, _, rfl, _⟩ := hi
  have := N.y_lt (.inl h)
  unfold panelTime
  omega

def middle (z : Symbol H D) (i : Site H D W J) (t : ℕ) : Prop :=
  (∃ r < 8, i = short F z r ∧ t = 3 * u + 2 + r) ∨
    N.viaPatch M z i t ∨ N.viaPanel P z i t

theorem middle_end (hu : 10 ≤ u) {z : Symbol H D} {i : Site H D W J} {t : ℕ}
    (hi : N.middle F P z i t) : t < 6 * u := by
  rcases hi with ⟨r, hr, _, rfl⟩ | h | h
  · omega
  · have := N.patch_bounds h
    omega
  have := N.panel_bounds P h
  omega

theorem middle_exclusive {z : Symbol H D} {i k : Site H D W J} {t : ℕ}
    (hi : N.middle F P z i t) (hk : N.middle F P z k t) : i = k := by
  rcases hi with ⟨r, hr, rfl, ht⟩ | ha | hb <;>
    rcases hk with ⟨s, hs, rfl, he⟩ | hc | hd
  · rw [show r = s by omega]
  · have := N.patch_bounds hc
    omega
  · have := N.panel_bounds P hd
    omega
  · have := N.patch_bounds ha
    omega
  · exact N.patch_exclusive ha hc P.simple
  · have := N.patch_bounds ha
    have := N.panel_bounds P hd
    omega
  · have := N.panel_bounds P hb
    omega
  · have := N.panel_bounds P hb
    have := N.patch_bounds hc
    omega
  exact N.panel_exclusive P hb hd

def reserve : Vertex H D W → Site H D W J → ℕ → Prop
  | .inl (false, x) => N.left F x
  | .inl (true, x) => N.right F x
  | .inr z => fun i t => N.middle F P z i t ∨ N.late F z i t

def booking (hu : 10 ≤ u) : OrderedBooking (Vertex H D W) (Site H D W J) (9 * u + 1) where
  rank := N.rank
  unique := N.rank_inj
  offer := N.reserve F P
  exclusive := by
    rintro (⟨_ | _, x⟩ | z) i k t hi hk
    · exact N.left_exclusive F hi hk
    · exact N.right_exclusive F hu hi hk
    change N.middle F P z i t ∨ N.late F z i t at hi
    change N.middle F P z k t ∨ N.late F z k t at hk
    rcases hi with hi | hi <;> rcases hk with hk | hk
    · exact N.middle_exclusive F P hi hk
    · exact (not_lt.mpr (N.late_start F hk) (N.middle_end F P hu hi)).elim
    · exact (not_lt.mpr (N.late_start F hi) (N.middle_end F P hu hk)).elim
    exact N.late_exclusive F hi hk

end PauliReadout.PairedLatin.Numbering
