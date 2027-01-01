/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Linked
import FTQCLean.FT.Surface.Routing.Operations.Positions

/-!
# Exact elementary times for the two input ports

A Z ancilla feeds the X correction at offset 10. An X ancilla
feeds the Z correction at offset 20. The feedback pulse occupies
the very next layer after the last such readout.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.Calendar (Wired supply signal)
open Initialization.Patch (Slots Controller)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

open Memory.Extraction (zBeat xBeat)
open Timed.SpaceTime.Wiring.Extraction (at_round)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z)

theorem timing : Timing G (fun a => (Timed.Calendar.patchTime G a).val) where
  first i _ := at_round i 10
  second i _ := at_round i 20
  apply q := Nat.succ.inj (Timed.Offset.last_scan G.R (T := Fintype.card P) q)

theorem final_read (t : G.Location → ℕ) (h : Timing G t) (c : X) (q : P) :
    t (.inl ⟨(Fin.last _, xBeat Memory.Extraction.last), Sum.inl c⟩) + 1 = t (.inr q) := by
  rw [h.second, h.apply, Fin.val_last]
  omega

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
