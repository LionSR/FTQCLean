/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Endpoints

/-!
# The coupled circuit starts and finishes without X errors

All other data occurrences and both syndrome scans retain
their original independent fault bits.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

theorem start_clear (i : Fin (Fintype.card P + 1)) :
    beforeX (atRound (omitEnds B M S) i) = 0 := by
  funext q
  change (physical B M (S \ tips B M) (B.table.place (startAt B i q)).1
    (B.table.place (startAt B i q)).2).1.1 = 0
  rw [located]
  have e : label B M (startAt B i q) =
      stamp (if i.castSucc = 0 then M.entry q
        else if i.castSucc = Fin.last _ then M.exit q else 0) := rfl
  rw [e]
  split
  · next h =>
      by_cases g : i = 0
      · subst i
        have z : M.entry q = 0 := by
          by_contra bad
          exact (mem_sdiff.mp h).2 (mem_union_left _ (mem_map.mpr
            ⟨q,F2.mem_support.mpr bad,rfl⟩))
        simp [z, stamp]
      simp [g, stamp]
  rfl

theorem finish_clear (q : P) :
    (finalMark (omitEnds B M S) q).1 = 0 := by
  change (physical B M (S \ tips B M) (B.table.place (Patch.last B q)).1
    (B.table.place (Patch.last B q)).2).1.1 = 0
  rw [located]
  have e : label B M (Patch.last B q) =
      stamp (if Fin.last (Fintype.card P + 1) = 0 then M.entry q
        else if Fin.last (Fintype.card P + 1) = Fin.last _ then M.exit q else 0) := rfl
  rw [e]
  split
  · next h =>
      have z : M.exit q = 0 := by
        by_contra bad
        exact (mem_sdiff.mp h).2 (mem_union_right _ (mem_map.mpr
          ⟨q,F2.mem_support.mpr bad,rfl⟩))
      simp [z, stamp]
  rfl

theorem data_clear (i : Fin (Fintype.card P + 1)) :
    data (B.R.xHistory (omitEnds B M S)) i.castSucc = 0 := by
  obtain ⟨a,d,_⟩ := both_scans B M (S \ tips B M) i
  rw [Round.x_data, Round.dataX, start_clear, add_zero]
  unfold omitEnds
  rw [Round.scanX, a, d, add_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
