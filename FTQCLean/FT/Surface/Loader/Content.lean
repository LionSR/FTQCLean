/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Gauge

/-!
# A released square has one ray for each fixed fault pattern

The first component determines the logical bit. The second
component can be large. It is preserved here so the argument
can cover subsequent operations that do observe the phase.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (b : ℕ) (f : Pulse P X Z)

noncomputable def phaseMask := remainder B.z b (B.R.zHistory f)

def Content (x : P → F2) : Prop :=
  ∀ (s : Z → F2) (r : Checks.Reports P Z), Detector.Matches B.x.H true (B.R.xHistory f) s r →
    B.x.state true (B.x.buffered true b r + final (B.R.xHistory f)) =
      B.x.state true x

theorem fixed_ray {x : P → F2} (h : Content B b f x) (r : Tape P X Z) :
    ∃ c : ℂ, B.vector false b f r =
      c • (Bell.pa (x,phaseMask B b f) *ᵥ B.goal false) := by
  rw [Patch.vector, Patch.decision_eq]
  refine B.pureWith false f r _ (x,phaseMask B b f) ?_ ?_
  · intro s hs
    simp only [Bool.not_false, Checks.gauge, ↓reduceIte, add_zero]
    exact h _ _ hs
  intro t ht
  exact phase_result _ _ _ ht

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
