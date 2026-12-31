/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowActiveCut
import FTQCLean.FT.SurfaceWindowLayout

/-!
# Carry failure at a real data job

Select a single reserved readout before the controller starts.
Use its actual address, time and label. The bit is loaded on its
usual noisy pulse and the other preparation tapes are retained.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Memory.Extraction (xStamp)
open Initialization.Patch (readAt)
open Initialization.Patch.Spike (fault second Handoff every_tape)
open Bell.LastPulse (weight)
open Route (marks)
open Timed.Calendar (Key idOf)

namespace Boundary

variable {K r n k : ℕ}

theorem size (K : ℕ) : 2 ≤ Fintype.card (SurfaceQubit (K + 1)) := by
  simp only [SurfaceQubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

def corner (K : ℕ) : SurfaceGrowth.RZ (K + 1) (K + 1) := (0, 0)

variable (a : Relay.RowIndex K r n k)

noncomputable def read : (Job.circuit (Basis.site a)).Event :=
  readAt (square (K + 1)) (second (size K)) (corner K)

noncomputable def key : Key K r n k := .inr (.inr ⟨Basis.site a, read a⟩)

noncomputable def path := Bell.LastPulse.path (idOf (key a))

theorem at_patch :
    Basis.pulses (path a) (Timed.fuse marks) true a =
      fault (square (K + 1)) (second (size K)) (corner K) := by
  have h : Lots.sub Job.circuit (Route.fresh (path a)) (Basis.site a) true = {read a} :=
    Route.at_source (Basis.site a) (read a)
  unfold Basis.pulses Initialization.Patch.Spike.fault Initialization.Patch.draw
    Memory.Extraction.Plan.draw Memory.Extraction.Reservation.path
  erw [h]
  rfl

theorem before (hk : 0 < k) (i : Fin n) :
    let a := Basis.atData K r hk i
    Timed.SpaceTime.Epoch.time (key a) < Timed.start K r := by
  intro i'
  rw [key, Timed.SpaceTime.Epoch.job_time, ← Timed.SpaceTime.Epoch.data (K := K) (r := r) hk i,
    ← (Timed.SpaceTime.Epoch.ready (Basis.site i')).1]
  exact Nat.add_lt_add_left (Fin.isLt _) _

end Boundary

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
