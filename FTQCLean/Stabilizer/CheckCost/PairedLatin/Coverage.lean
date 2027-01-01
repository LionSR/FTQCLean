/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Blueprint

/-!
# Every required crossing has a partner

The board covers most of the crossings between the three large
classes. The extra sparse sites close exactly the gaps left by the
omission rule, including the crossings at the stars and chords.
-/

namespace Symp.Checks.PairedLatin.Filling

variable {H D W : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] {M : Chords H W} (F : Filling M D)

/-- Pair edges supplied by the degree-two sites and the triangles. -/
noncomputable def given := supplied F.doubles F.triangles

private theorem across (i j : Track (H ⊕ D) W) :
    ∃ e, F.given e = (axis false i, axis true j) := by
  by_cases h : (i, j) ∈ board (H ⊕ D) W
  · exact ⟨.inr (.inl ⟨(i, j), h⟩, 2), rfl⟩
  rw [mem_board, not_or, not_not] at h
  obtain ⟨rfl, hn⟩ := h
  rcases i with i | i | i
  · exact (hn rfl).elim
  · exact ⟨.inl (.inl (.inl i)), rfl⟩
  exact ⟨.inl (.inl (.inr i)), rfl⟩

private theorem left (i : Track (H ⊕ D) W) (z : Symbol H D) :
    ∃ e, F.given e = (axis false i, mark z) := by
  rcases F.left_address i z with ⟨e, rfl, rfl⟩ | h
  · exact ⟨.inr (.inl e, 0), rfl⟩
  rcases left_missing i z h with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl | rfl⟩ | ⟨w, rfl, rfl | rfl⟩
  · exact ⟨.inl (.inr (false, p)), rfl⟩
  · exact ⟨.inr (.inr (false, .inl p), 2), rfl⟩
  · exact ⟨.inr (.inr (false, .inl p), 0), rfl⟩
  · exact ⟨.inr (.inr (false, .inr w), 2), rfl⟩
  exact ⟨.inr (.inr (false, .inr w), 0), rfl⟩

private theorem right (i : Track (H ⊕ D) W) (z : Symbol H D) :
    ∃ e, F.given e = (axis true i, mark z) := by
  rcases F.right_address i z with ⟨e, rfl, rfl⟩ | h
  · exact ⟨.inr (.inl e, 1), rfl⟩
  rcases F.right_missing i z h with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl | rfl⟩ | ⟨w, rfl, rfl | rfl⟩
  · exact ⟨.inl (.inr (true, p)), rfl⟩
  · exact ⟨.inr (.inr (true, .inl p), 2), rfl⟩
  · exact ⟨.inr (.inr (true, .inl p), 0), rfl⟩
  · exact ⟨.inr (.inr (true, .inr w), 2), rfl⟩
  exact ⟨.inr (.inr (true, .inr w), 0), rfl⟩

theorem cover (i : Inventory H D W) : ∃ e, F.given e = F.required i := by
  rcases i with ⟨x, y⟩ | ⟨⟨b, x⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩
  · exact F.across x y
  · cases b
    · exact F.left x z
    exact F.right x z
  · exact ⟨.inr (.inr (b, .inl p), 1), by cases b <;> rfl⟩
  exact ⟨.inr (.inr (b, .inr w), 1), by cases b <;> rfl⟩

end Symp.Checks.PairedLatin.Filling
