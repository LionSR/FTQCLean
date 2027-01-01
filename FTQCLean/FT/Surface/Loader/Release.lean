/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Collision
import FTQCLean.FT.Surface.Loader.Equalizer

/-!
# Every coordinate has a common released state

When there is no trigger even the support remains unchanged.
In both cases all positive-weight tapes are covered. The
representative need not belong to the code.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared

variable {m : ℕ} (b : ℕ) (S : Finset (Row.Site m))

theorem determined {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (f : Pulse P X Z) :
    ∃ j, Content B b f j := by
  let g := B.R.xHistory f
  let r : Checks.Reports P Z := fun i => FrameDem.record B.x.H g i.castSucc
  refine ⟨B.x.buffered true b r + final g,?_⟩
  intro s t h
  have e : t = r := by
    funext i
    rw [h.2, h.1 rfl, add_zero]
  rw [e]

theorem common (x : F2) :
    ∃ u : Square m, (draw b (pulse b S) x).Ensures
          (fun a => Scanned.Phase a.ket u.ket) ∧
        (draw b (pulse b (reduce S b)) (switch S b x)).Ensures
          (fun a => Scanned.Phase a.ket u.ket) := by
  classical
  by_cases h : Trigger b S
  · rw [reduce, switch, ite_eq_left h, ite_eq_left h]
    exact collision b S x h
  rw [reduce, switch, ite_eq_right h, ite_eq_right h]
  obtain ⟨j,hj⟩ := determined b (square m) (pulse b S)
  exact ⟨_,landed b _ x hj,landed b _ x hj⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
