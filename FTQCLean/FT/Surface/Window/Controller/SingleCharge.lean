/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.FinalJob
import FTQCLean.FT.Surface.Window.Controller.Pool
import FTQCLean.FT.Surface.Prepared.Combined

/-!
# Charging the comparison residual directly

The comparison draw is only used to establish a good-branch equality.
The witness pullback goes straight to the original physical locations.
Fresh jobs are paid in parallel, separately from the direct circuit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Route.Space K A B)) (L : Ω → Route.Space K A B → Stamp)

theorem joint_charge {ρ : Route.Space K A B → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical r)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (Route.joint (pool path L).path (pool path L).mark) r := by
  let d := Route.residual (pool path L).path (pool path L).mark
  refine Charges.sum pos ?_ (Charges.parallel (fun j ω => support (d ω j)) (fun _ => pos _) ?_)
  · rw [same_direct]
    exact Charges.direct _ _ (fun _ => pos _) (fun _ => (bound _).trans (physical_le hr hu))
  intro j
  unfold d Route.residual Lots.frames
  rw [job_path, job_marks]
  exact Job.charge j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) (fun _ => pos _) (fun _ => bound _) hr hu

theorem transfer {ρ : Route.Space K A B → ℝ} {r b : ℝ} {E : Ω → Prop}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical (r / 2))
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (w : Witnessed (Route.mixed (pool path L).path (pool path L).mark)
      (fun _ => r) univ E b) : Witnessed path ρ univ E b :=
  (joint_charge path L pos bound (by positivity) (by linarith)).transfer pos
    ((Route.graph K A B).transfer _ (ρ := fun _ => r / 2) (fun _ => by positivity) hr hu
      (fun _ => by simp)
      (Route.cover _ _) w)

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
