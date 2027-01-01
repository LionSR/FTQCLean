/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Patch

/-!
# A computational-basis preparation with unrestricted phase faults

Only one component needs a prescribed logical class. The other
component may have any syndrome or logical value and may depend
on the private projection outcomes. Incompatible branches have
zero amplitude by the physical preparation identity.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (b : ℕ)

theorem one_component (f : Pulse P X Z) (r : Tape P X Z) (x : P → F2)
    (hx : ∀ s, Detector.Matches B.x.H true (B.R.xHistory f) s (fun i => (r i).1) →
      B.x.state true (B.x.buffered true b (fun i => (r i).1) + final (B.R.xHistory f)) =
        B.x.state true x) :
    ∃ (z : P → F2) (c : ℂ), B.vector false b f r =
      c • (Bell.pa (x,z) *ᵥ B.goal false) := by
  let u := (r 0).2 + FrameDem.record B.z.H (B.R.zHistory f) 0
  let z := (B.decision false b r).2 + final (B.R.zHistory f) + B.z.gauge false u
  refine ⟨z, B.pureWith false f r (B.decision false b r) (x,z) ?_ ?_⟩
  · intro s hs
    rw [B.decision_eq]
    simp only [Bool.not_false, Checks.gauge, ↓reduceIte, add_zero]
    exact hx s hs
  intro t ht
  have e : u = t := by
    unfold u
    have a := ht.2 0
    simp only [Fin.castSucc_zero] at a
    rw [a, add_right_comm, F2.vec_add_self, zero_add]
  rw [← e]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
