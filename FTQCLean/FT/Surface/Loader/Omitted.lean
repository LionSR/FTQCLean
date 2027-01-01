/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Cleared

/-!
# The compatible record after omitting the two end pieces

The data history has zero X component, but the transient
report flips are exactly the same as before.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

theorem acc_clear (i : Fin (Fintype.card P + 1)) :
    acc (B.R.xHistory (omitEnds B M S)) i.castSucc = 0 := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, acc_zero, ← Fin.castSucc_zero, data_clear]
  | succ i ih =>
    rw [FrameDem.acc_succ, data_clear, zero_add, ih]

theorem final_clear : final (B.R.xHistory (omitEnds B M S)) = 0 := by
  rw [Trellis.acc_terminal, Round.x_end, acc_clear,
    funext (finish_clear B M S), add_zero]
  rfl

theorem reports_same (i : Fin (Fintype.card P + 1)) :
    spikes B M (S \ tips B M) i = spikes B M S i := by
  classical
  funext c
  have away : B.readAt i c ∉ tips B M := by
    intro h
    exact Sum.inr_ne_inl (address B M h).1
  by_cases h : B.readAt i c ∈ S <;> by_cases e : M.spot i c <;>
    simp [spikes,reported,away,h,e]

theorem plain_record {s : Z → F2} {r : Fin (Fintype.card P + 1) → Z → F2}
    (h : Detector.Matches B.x.H true (B.R.xHistory (omitEnds B M S)) s r) :
    r = spikes B M S := by
  funext i
  rw [h.2, h.1 rfl, add_zero, Trellis.record_eq, acc_clear,
    Matrix.mulVec_zero, zero_add, omitEnds, measured, reports_same]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
