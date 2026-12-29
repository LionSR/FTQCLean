/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Flanks

/-!
# Meeting the extra pairs in opposite-index order

The earlier of two centers uses the reversed index of the
later one. The direction of their interaction therefore agrees
with the direct order on every dense panel. No slot is added
to the one-per-row window at the common site.
-/

open Finset Symp.Checks.PairedLatin Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.PairedLatin.Numbering

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J] {M : Chords H W} {u : ℕ}
  (N : Numbering H D W u) (F : Filling M D) (P : Panels M J) (hu : 10 ≤ u)

theorem patch_offer {b : Bool} {w : W} {h k : H} (he : ends (h, k) = ends (M.x b w, M.y b w)) :
    (N.booking F P hu).offer (anchor h) (chord b w) (N.patchTime k) :=
  Or.inl (Or.inr (Or.inl ⟨h, k, rfl, rfl, b, w, rfl, he⟩))

private theorem patch_order {b : Bool} {w : W} {h k : H}
    (he : ends (h, k) = ends (M.x b w, M.y b w))
    (hl : N.y (.inl h) < N.y (.inl k)) :
    (N.booking F P hu).Ready (chord b w)
      (fun j => j = axis b (patch w) ∨ j = anchor h ∨ j = anchor k) := by
  have hh := N.y_lt (.inl h)
  have hk := N.y_lt (.inl k)
  have ht := N.side_end b (patch w)
  have hf : ends (k, h) = ends (h, k) := ends_eq.mpr (Or.inr ⟨rfl, rfl⟩)
  refine OrderedBooking.triple (N.side_offer F P hu b (patch w) ?_)
    (N.patch_offer F P hu he) (N.patch_offer F P hu (hf.trans he))
    (N.side_rank F P hu b _ (center (.inl h))) ?_ ?_ ?_ ?_
  · rfl
  · change 6 * u + N.y (.inl h) < 6 * u + N.y (.inl k)
    omega
  all_goals unfold patchTime; omega

theorem chord_ready (b : Bool) (w : W) :
    Ready (N.booking F P hu) (chord b w) (triangle (F.triangles (.inr (b, .inr w)))) := by
  rw [show F.triangles (.inr (b, .inr w)) = (axis b (patch w), anchor (M.x b w),
    anchor (M.y b w)) by cases b <;> rfl]
  apply ready_triangle
  rcases lt_trichotomy (N.y (.inl (M.x b w))) (N.y (.inl (M.y b w))) with hl | hl | hl
  · exact N.patch_order F P hu rfl hl
  · exact (M.apart b w (Sum.inl.inj (N.y_inj hl))).elim
  apply (N.patch_order F P hu (b := b) (w := w) (ends_eq.mpr (Or.inr ⟨rfl, rfl⟩)) hl).mono
  rintro _ (rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  exact Or.inr (Or.inl rfl)

theorem panel_ready (j : J) :
    Ready (N.booking F P hu) (.inr (some j)) (P.panel anchor j) := by
  let f := fun v => 3 * u + 10 + u + (N.rank v - 6 * u)
  refine ⟨f, fun v hv => ?_, ?_⟩
  · have hn : v ∈ (P.left j ∪ P.right j).map anchor := by
      simpa [Panels.panel, map_union, mem_union] using hv
    obtain ⟨h, hh, rfl⟩ := mem_map.mp hn
    have he : f (anchor h) = N.panelTime h := by
      change 3 * u + 10 + u + (6 * u + N.y (.inl h) - 6 * u) = _
      rw [Nat.add_sub_cancel_left]
      rfl
    rw [he]
    refine ⟨Or.inl (Or.inr (Or.inr ⟨h, rfl, rfl, j, rfl, hh⟩)), ?_⟩
    have := N.y_lt (.inl h)
    unfold panelTime
    omega
  intro v hv w _ hl
  have hn : v ∈ (P.left j ∪ P.right j).map anchor := by
    simpa [Panels.panel, map_union, mem_union] using hv
  obtain ⟨h, _, rfl⟩ := mem_map.mp hn
  have hh : 6 * u ≤ N.rank (anchor h) := Nat.le_add_right _ (N.y (.inl h))
  change N.rank (anchor h) < N.rank w at hl
  unfold f
  omega

/-- Every site has a locally increasing acceptance of the offers. -/
theorem ready (hw : Fintype.card W = Fintype.card (H ⊕ D))
    (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) (i : Site H D W J) :
    Ready (N.booking F P hu) i ((F.light hw P.simple).join (P.heavy ht) i) := by
  rcases i with ((p | ⟨b, p⟩) | (e | ⟨b, p | w⟩) | p) | (_ | j)
  · exact N.diag_ready F P hu p
  · exact N.flank_ready F P hu b p
  · exact N.cell_ready F P hu e
  · exact N.corner_ready F P hu b p
  · exact N.chord_ready F P hu b w
  · exact N.fork_ready F P hu p
  · exact N.root F P hu
  exact N.panel_ready F P hu j

end PauliReadout.PairedLatin.Numbering
