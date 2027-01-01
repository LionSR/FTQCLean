/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Track
import FTQCLean.FT.Surface.Routing.Operations.Leaf

/-!
# The six layers of a raw magic-state encoder

All five input legs start at the marked product preparations.
The following five layers each use both pins of the chosen
CNOT and the three explicit idles from the encoder ledger.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Encoder

noncomputable def pin (q : Raw.Wire) : Fin 6 → Pin Raw.Idle.Address :=
  Fin.cases (.inl (.inl q), false) (fun i => PatchWire.raw i q)

def time (x : Pin Raw.Idle.Address) := (Calendar.rawTime x.1).val

theorem tick (q : Raw.Wire) (i : Fin 6) : time (pin q i) = i.val := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (Calendar.rawTime (PatchWire.gateAt j _).1).val = _
    rw [PatchWire.gate_time]

theorem unique {q v : Raw.Wire} {i j : Fin 6} (e : pin q i = pin v j) :
    q = v ∧ i = j := by
  have h := congrArg time e
  rw [tick, tick] at h
  obtain rfl := Fin.ext h
  refine ⟨?_, rfl⟩
  cases i using Fin.cases with
  | zero => exact Sum.inl.inj (Sum.inl.inj (Prod.mk.inj e).1)
  | succ j => exact (PatchWire.raw j).injective e

noncomputable def piece (q : Raw.Wire) :=
  track (d := 5) (A := Pin Raw.Idle.Address) ⟨pin q, fun _ _ e => (unique e).2⟩

theorem apart : Part.separate piece := by
  intro q v i j h
  exact (unique (q := q) (v := v) (i := i) (j := j) h).1

noncomputable def edges := Part.parallel piece apart

theorem timed : edges.timed time := by
  apply Part.timed
  exact fun q => chain.timed 5 0 fun i => (tick q i).trans (Nat.zero_add _).symm

theorem route (q : Raw.Wire) (i : Fin 5) :
    edges.edge (pin q i.castSucc) (pin q i.succ) :=
  Part.link piece apart (i := q) (a := i.castSucc) (b := i.succ) (chain.step i)

theorem born (q : Raw.Wire) : edges.source (.inl (.inl q), false) :=
  Part.source piece apart (i := q) (a := (0 : Fin 6)) (chain.first 5)

theorem finish (q : Raw.Wire) : edges.sink (PatchWire.raw 4 q) :=
  Part.sink piece apart (i := q) (a := (5 : Fin 6)) (chain.last 5)

theorem final_time (q : Raw.Wire) : time (PatchWire.raw 4 q) = 5 := tick q 5

end Encoder

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
