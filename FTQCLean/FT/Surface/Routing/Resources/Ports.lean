/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Blocks

/-!
# Boundary pins of the disjoint reservation blocks

Every supplied preparation ends at its due time. The interfaces
below use the same physical locations as the recursive patch
network, including reset and leaf outputs.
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

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

variable (mode : PatchWire.Port K r n k → Bool)

noncomputable def produced (j : Basis.Slot K r n k) : Job.Shape j ↪ Leg K r n k :=
  (Preparation.output j).trans (jobPin j)

theorem end_time (j : Basis.Slot K r n k) (q : Job.Shape j) :
    instant (produced j q) + 1 = Epoch.due j := by
  let x := Preparation.output j q
  change Epoch.time (.inr (.inr ⟨j, x.1⟩)) + 1 = _
  rw [Epoch.job_time, add_assoc, ← (Epoch.ready j).1]
  exact congrArg (Epoch.beginAt j + ·) (Preparation.finish_time j q)

theorem released (j : Basis.Slot K r n k) (q : Job.Shape j) :
    (base mode).sink (produced j q) :=
  Part.sink _ (separate mode) (i := .inr (.inr j))
    (a := Preparation.output j q) (Preparation.released j q)

theorem product (x : Product K r n k) (q : Q K) :
    (base mode).sink (emit x q) := by
  rcases x with ⟨a, b⟩|⟨a, e⟩|s
  · exact Part.sink _ (separate mode) (i := .inl a)
      (a := Row.contact K (side b q) .feedback) (Row.output K _ _)
  · exact released mode (Job.extra a e) q
  exact Part.sink _ (separate mode) (i := .inr (.inl s))
    (a := PatchWire.leaf K q) (Growing.finished q)

theorem input (x : PatchWire.Port K r n k × Bool) (s : Bool) (q : Q K) :
    (base mode).source (inlet x s q) :=
  Part.source _ (separate mode) (i := .inl x.1)
    (a := (PatchWire.newInput s (side x.2 q), false)) (Row.input K _ _ _)

theorem ancilla (a : PatchWire.Port K r n k) (q : Patches (K + 1)) (p : Bool) :
    (base mode).source (rowPin a (Row.contact K q (Route.basis p))) :=
  Part.source _ (separate mode) (i := .inl a)
    (a := Row.contact K q (Route.basis p)) (Row.supply K _ _ _)

theorem strip (s : Seeds r k) (x : Seed.Output K) (p : Bool) :
    (base mode).source (seedPin n s (Growing.contact x p)) :=
  Part.source _ (separate mode) (i := .inr (.inl s))
    (a := Growing.contact x p) (Growing.supply x p)

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
