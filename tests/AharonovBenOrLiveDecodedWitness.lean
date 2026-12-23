/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LiveDecodedWitness

/-! # Exact shared-location witnesses and fixed-cut headroom. -/

open Finset
open FTQCLean.AharonovBenOr

noncomputable section

private def identityClock : Fin 3 ↪ Fin 3 := Function.Embedding.refl _

private def overlappingFoot (l : Fin 3) : Finset (Fin 2) :=
  if l = 2 then {1} else {0}

/-- Two original occurrences hitting the same column give one, not two. -/
example : (OccurrenceCover.columns identityClock overlappingFoot {0, 1}).card = 1 := by
  decide

/-- All three original occurrences can hit just two columns. -/
example : (OccurrenceCover.columns identityClock overlappingFoot univ).card = 2 := by
  decide

/-- The extra location can be dropped, with the original clock unchanged. -/
example : ∃ g ⊆ (univ : Finset (Fin 3)), g.card = 2 ∧
    2 ≤ (OccurrenceCover.columns identityClock overlappingFoot g).card := by
  exact OccurrenceCover.exists_column_witness identityClock overlappingFoot
    (by decide) univ 2 (by decide)

/-- Empty witnesses are allowed at the zero column cutoff query. -/
example : ∃ g ⊆ (∅ : Finset (Fin 3)), g.card = 0 ∧
    0 ≤ (OccurrenceCover.columns identityClock overlappingFoot g).card := by
  exact OccurrenceCover.exists_column_witness identityClock overlappingFoot (by decide)
    ∅ 0 (Nat.zero_le _)

/-- Deleting a marked physical location never adds a column. -/
example : OccurrenceCover.columns identityClock overlappingFoot {0, 2} ⊆
    OccurrenceCover.columns identityClock overlappingFoot univ :=
  OccurrenceCover.columns_mono_draw identityClock overlappingFoot (subset_univ _)

/-- The decoder may be asymmetric, with a tighter phase constraint. -/
example : NativeCleanStack.CutHeadroom 1 4 3 7 6 := by
  apply NativeCleanStack.CutHeadroom.of_le (m := 2)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide

/-- A non-strict distance separation is not headroom. -/
example : ¬ NativeCleanStack.CutHeadroom 2 4 2 7 4 := by
  intro h
  have := h.phaseStrict
  omega

/-- Degree five permits two jointly admitted arbitrary columns. -/
example : NativeCleanStack.CutHeadroom 2 5 2 11 6 :=
  NativeCleanStack.CutHeadroom.polynomial 5

/-- Neither a large dit radius nor a chosen decoder phase radius
can turn a third arbitrary column into this certificate. -/
example : ¬ ∃ qx qz, NativeCleanStack.CutHeadroom 3 qx qz 11 6 := by
  rw [NativeCleanStack.exists_polynomial_cutHeadroom_iff 5]
  decide

end
