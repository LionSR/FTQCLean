/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Source
import FTQCLean.FT.Surface.Timed.Factory.Physical

/-!
# One failure witness on the original draw

Reinterpreting the supplied state changes neither the physical
factory inputs nor the controller operating on the stock. The
remaining failure test is the original circuit test, pulled
back without a second charge for early commitments.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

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

def Bad := Prepared.Bad (pool f M).path (pool f M).mark

theorem witnessed {ρ : Location K r n k → ℝ} (pos : ∀ e, 0 ≤ ρ e) (hp : ∀ e, ρ e ≤ Prepared.rate) :
    Witnessed f ρ univ (Bad f M) (budget K r n k) := by
  rw [Prepared.rate_eq] at hp
  exact transfer f M pos hp Sweep.Latency.Concurrent.Live.rate_pos.le effective_le
    (joint_bound _ (pool f M).mark)

end

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
