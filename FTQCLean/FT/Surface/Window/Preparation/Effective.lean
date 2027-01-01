/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.ReadMark

/-!
# Effective history of an isolated preparation readout error

All data locations and the complementary X checks remain clean.
The observed Z shift is exactly the marked bit on that row.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem
open Memory.Extraction (Plan Reservation atRound frameOrder finalMark single
    zBeat xBeat zDraw xDraw readFault Scan)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z)

namespace Spike

variable (j : Fin (Fintype.card P + 1)) (c : Z)

theorem data_zero (i : Fin (Fintype.card P + 2)) :
    data (B.R.xHistory (fault B j c)) i = 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [Memory.Extraction.Round.x_end]
    funext q
    simp [finalMark, exact_mark]
  | cast i =>
    rw [Memory.Extraction.Round.x_data, Memory.Extraction.Round.dataX,
      Memory.Extraction.Round.scanX, (scans B j c i).1, (scans B j c i).2,
      Scan.frame_zero, Scan.read_frame]
    have e : Memory.Extraction.beforeX (atRound (fault B j c) i) = 0 := by
      funext p
      simp [Memory.Extraction.beforeX, atRound, frameOrder, exact_mark]
    rw [e]
    rfl

theorem report (i : Fin (Fintype.card P + 1)) :
    FrameDem.flip (B.R.xHistory (fault B j c)) i = delta j c i := by
  rw [Memory.Extraction.Round.z_report, Memory.Extraction.Round.zFlip,
    (scans B j c i).1, (scans B j c i).2, Scan.frame_zero, Scan.read_frame]
  change delta j c i + _ *ᵥ (0 : P → F2) = _
  rw [Matrix.mulVec_zero, add_zero]

theorem support_bound : (F2.support (B.R.xHistory (fault B j c))).card ≤ 1 := by
  refine (card_le_card (t := {Sum.inr (j, c)}) ?_).trans_eq (card_singleton _)
  rintro (⟨i, p⟩|⟨i, z⟩) h
  · have u := congrFun (data_zero B j c i) p
    exact ((F2.mem_support.mp h) u).elim
  have u := F2.mem_support.mp h
  change FrameDem.flip (B.R.xHistory (fault B j c)) i z ≠ 0 at u
  rw [report] at u
  by_cases a : i = j <;> by_cases b : z = c <;> simp_all [delta]

end Spike

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
