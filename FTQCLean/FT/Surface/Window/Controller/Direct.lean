/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Source
import FTQCLean.FT.Surface.Timed.Factory.Batch

/-!
# Invariance of the circuit following the supplies

The raw seed, every stage of growth, the factory tree and each data
layer see the sampled blocks and the original direct faults. Hence a
comparison on the supply addresses never changes these operations.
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

theorem same_base : Route.base (pool path L).path = Route.base path := by
  unfold Route.base
  rw [same_direct]

theorem same_stamps :
    Route.stamps (pool path L).path (pool path L).mark = Route.stamps path L := by
  unfold Route.stamps
  rw [same_base]
  rfl

variable [DecidableEq B]

theorem same_port : Route.port (pool path L).path (pool path L).mark = Route.port path L := by
  unfold Route.port Route.device
  rw [same_stamps, same_base]

theorem same_leaf : Route.leaf (pool path L).path (pool path L).mark = Route.leaf path L := by
  unfold Route.leaf Route.stage Route.native Route.encoder Route.leafLabels
  rw [same_stamps, same_base]

section

variable {r n k : ℕ} (f : Ω → Finset (Location K r n k)) (M : FaultLabels Ω K r n k)

theorem roots_eq : Timed.roots (pool f M).path (pool f M).mark = Timed.roots f M := by
  unfold Timed.roots Timed.root leaves panel
  rw [same_leaf, same_port]

theorem program_eq : Timed.program (pool f M).path (pool f M).mark = Timed.program f M := by
  unfold Timed.program Timed.bank row
  rw [same_port]

end

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
