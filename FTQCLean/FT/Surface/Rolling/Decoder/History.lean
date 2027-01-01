/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Round
import FTQCLean.FT.Surface.Trellis.Preparation.Trace

/-!
# The complete observed component and the final data

The same native draw fixes both the possible detector records
and the physical data at the unobserved end of the patch.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

variable (ends : Ends B M S)
include ends

theorem accumulated (i : Fin (Fintype.card P + 1)) :
    acc (B.R.xHistory (physical B M S)) i.castSucc = M.entry := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, acc_zero, ← Fin.castSucc_zero, datum _ _ _ _ ends, ite_eq_left rfl]
  | succ i ih =>
    rw [FrameDem.acc_succ, datum _ _ _ _ ends, ite_eq_right (Fin.succ_ne_zero _), zero_add, ih]

theorem output : final (B.R.xHistory (physical B M S)) = M.entry + M.exit := by
  rw [Trellis.acc_terminal, Round.x_end, accumulated _ _ _ ends,
    funext (at_exit _ _ _ ends), add_comm]

theorem observed {s : Z → F2} {r : Fin (Fintype.card P + 1) → Z → F2}
    (matchX : Detector.Matches B.x.H true (B.R.xHistory (physical B M S)) s r) :
    r = fun i => B.x.H *ᵥ M.entry + spikes B M S i := by
  funext i
  rw [matchX.2, matchX.1 rfl, add_zero, Trellis.record_eq,
    accumulated _ _ _ ends, measured]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
