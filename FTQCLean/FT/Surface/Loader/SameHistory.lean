/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Endpoints

/-!
# The full phase-error history survives the coupling

The ordinary and rotated scans see the same physical draws.
The endpoint pulses have the same Z coordinates, including
at the last, unobserved correction.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

variable (i : Fin (Fintype.card P + 1))

theorem at_z :
    zDraw (atRound (omitEnds B M S) i) = zDraw (atRound (physical B M S) i) := by
  funext q t
  cases q <;> exact on_scan B M S _ _ (by exact Sum.inr_ne_inl)

theorem at_x :
    xDraw (atRound (omitEnds B M S) i) = xDraw (atRound (physical B M S) i) := by
  funext q t
  cases q <;> exact on_scan B M S _ _ (by exact Sum.inr_ne_inl)

theorem same_z :
    B.R.zHistory (omitEnds B M S) = B.R.zHistory (physical B M S) := by
  have init (j : Fin (Fintype.card P + 1)) :
      beforeZ (atRound (omitEnds B M S) j) = beforeZ (atRound (physical B M S) j) :=
    funext fun _ => phase_bit B M S _
  funext q
  rcases q with ⟨j,a⟩|⟨j,a⟩
  · change data (B.R.zHistory (omitEnds B M S)) j a =
      data (B.R.zHistory (physical B M S)) j a
    induction j using Fin.lastCases with
    | last =>
      rw [Round.z_end, Round.z_end]
      exact phase_bit B M S _
    | cast j =>
      rw [Round.z_data, Round.z_data, Round.dataZ, Round.dataZ,
        Round.scanZ, Round.scanZ, init, at_x, at_z]
  change FrameDem.flip (B.R.zHistory (omitEnds B M S)) j a =
    FrameDem.flip (B.R.zHistory (physical B M S)) j a
  rw [Round.x_report, Round.x_report, Round.xFlip, Round.xFlip, at_x]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
