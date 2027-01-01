/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Production
import FTQCLean.FT.Surface.Timed.Clock.Supplied

/-!
# Every register packet has an addressed production schedule

Each possible load consumes the root as soon as it is ready. The
addresses include each child factory, all standby memory, and every
growth strip back to the raw qubits. No success hypothesis enters
these schedule facts.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

namespace Clock

variable (ω : Ω)

noncomputable def markers (j : Fin (8 * k)) : Markers K r :=
  fun a => strike path L ω (.inr (j, a))

noncomputable def sources (j : Fin (8 * k)) : Sources K r :=
  fun b => Seed.strike path L ω (j, b)

variable (v : Stock K r n k) (j : Fin (8 * k))

theorem produces_root :
    Production K r (markers path L ω j) (sources path L ω j) (duration K r)
      (root path (fuse L) ω v j) :=
  produces _ _ _ _ (fun _ => assigned path L ω v _) (fun _ => Seed.wired path L ω v _)

theorem arrives :
    Production K r (markers path L ω j) (sources path L ω j) (duration K r)
      (root path (fuse L) ω v j) ∧
      launch K j.val + duration K r = boundary K r j.val + span (K + 1) ∧
      launch K j.val + duration K r ≤ depth K r k := by
  refine ⟨produces_root path L ω v j, ?_, ends K r j⟩
  rw [delivery, contiguous]

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
