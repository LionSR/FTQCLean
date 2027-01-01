/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Effective

/-!
# Measured preparation reports without postselection

Every positive-mass tape of the noisy zero preparation has the stated
Z record. The other family of reports is unrestricted by the test.
All private weights together sum to one.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem ZFrame CodeGrowth SurfaceGrowth
open Memory.Extraction (Plan Reservation atRound frameOrder finalMark single
    zBeat xBeat zDraw xDraw readFault Scan)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z)

namespace Spike

variable (j : Fin (Fintype.card P + 1)) (c : Z)

theorem recorded {b : ℕ} (r : Tape P X Z)
    (pos : 0 < mass (B.vector false b (fault B j c) r)) :
    ∀ i, (r i).1 = delta j c i := by
  let f := fault B j c
  have ne : B.prepare false f r ≠ 0 := by
    intro h
    rw [B.vector_weight, show B.prepare false (fault B j c) r = 0 from h] at pos
    simp at pos
  obtain ⟨s, t, a, e, ok⟩ := B.branch false f r
  have ha : a ≠ 0 := by intro h; exact ne (by simp [e, h])
  have nz : M B.G.HZ B.G.HX s t *ᵥ product false P ≠ 0 := by
    intro h
    exact ne (by simp [e, h])
  have hs : s = 0 := (B.first false nz).1 rfl
  intro i
  have h := (ok ha i).1
  have z : acc (B.R.xHistory f) i.castSucc = 0 := by
    simp [acc, f, data_zero]
  rw [z, Matrix.mulVec_zero, add_zero, hs, show FrameDem.flip (B.R.xHistory f) i =
    delta j c i from report B j c i] at h
  exact add_right_cancel (h.trans (F2.vec_add_self _).symm)

theorem detector_eq (b : ℕ) (r : Tape P X Z)
    (pos : 0 < mass (B.vector false b (fault B j c) r)) :
    Detector.changes true (fun i => (r i).1) =
      (Detector.dem B.x.H true (Fintype.card P)).H *ᵥ B.R.xHistory (fault B j c) := by
  apply Detector.on_record B.x.H true (u := 0)
  apply compatible B.x true _ _ _ (fun _ => rfl)
  intro i
  have z : acc (B.R.xHistory (fault B j c)) i.castSucc = 0 := by
    simp [acc, data_zero]
  rw [z, Matrix.mulVec_zero, add_zero, report, recorded B j c r pos, F2.vec_add_self]

end Spike

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
