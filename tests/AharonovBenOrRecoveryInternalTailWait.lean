/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.InternalTailWait

/-! # Exact slot and unchanged Kraus-index regressions for internal waits -/

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryInternalTailWait
open FTQCLean.AddressedFaultSupport (eval)
open Matrix

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Out := JointExtractionFault.Output (Fin 7) 11
private abbrev Wires := PrivateReports.Site (Fin 7) 11

-- An ideal named internal wait gives precisely the original chronological
-- stage, with no change to the clock position of the active gate.
example (C : LinearCode (ZMod 11) (Fin 7)) (j : Slot C 1 [0, 6]) :
    j.run (1 : Matrix Out Out ℂ) = eval (RecoveryFaultLocations.tailGates C 1 [0, 6]) := by
  simpa only [List.map_id] using j.run_one

-- Charging a one-site matrix at the declared slot cannot change the
-- output scope to another coordinate's lane.
example (C : LinearCode (ZMod 11) (Fin 7)) (j : Slot C 1 [0, 6])
    (K : Matrix (ZMod 11) (ZMod 11) ℂ) :
    transported j (ManyBody.placeAt (X := fun _ : Wires => ZMod 11) j.wire K) ∈
      ManyBody.supportedOperators (fun _ : Wires => ZMod 11)
        (PrivateReports.laneSites j.wire.1) :=
  transported_supported j
    (ManyBody.placeAt_mem_supportedOperators (X := fun _ : Wires => ZMod 11) j.wire K)

-- Exact channel normalization uses the same fault label, not a resampled
-- label of a neighboring touching gate.
example (C : LinearCode (ZMod 11) (Fin 7)) (j : Slot C 1 [0, 6])
    (K : KrausFamily Out Out) (hK : K.IsTP) :
    (transportedFamily j K).IsTP :=
  transportedFamily_isTP j K hK
