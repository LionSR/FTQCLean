/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Physical
import FTQCLean.FT.Surface.Timed.Clock.Absolute

/-!
# End-to-end certificate of the physical run

The static times are for the entire reservation, including
alternatives that will be discarded. Every preparation, raw leaf
and line used on the actual branch receives its marks from the
same global draw. The data controller has no private-tape input.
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
    (x : Logical.Bits n)
variable (fit : Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)

open Calendar (Key instant idOf due beginAt Builds Drives supply)
open Timed.Clock (Executes controllerRun table)

structure Scheduled (ω : Ω) : Prop where
  fixed : ∀ e : Key K r n k, instant hk e < depth K r k ∧
    fuse L ω (idOf e) = L ω (idOf e)
  jobs : ∀ j, Drives (supply path L ω j) (Basis.source path (fuse L) x ω j) ∧
    Builds (Calendar.cost j) (Basis.source path (fuse L) x ω j) ∧
    beginAt hk j + Calendar.cost j = due hk j ∧ due hk j ≤ depth K r k
  data : ∀ i : Fin n, due hk (Basis.site (Basis.atData K r hk i)) = start K r
  work : due hk (Route.workJob (.inl (Basis.first K r n hk))) = start K r
  bell : ∀ (a : PortIndex K r n k) b c,
    due hk (Job.ancilla a b c) = Calendar.begins hk a + scan (K + 1)
  resets : ∀ (a : PortIndex K r n k) b,
    due hk (Job.extra a (.inr (.inl b))) = Calendar.begins hk a + span (K + 1)
  devices : ∀ (v : Stock K r n k) a,
    Assigned (Route.port path (fuse L) ω v a) (strike path L ω a)
  seeds : ∀ (v : Stock K r n k) b,
    Seed.Wired (Seed.strike path L ω b) (Route.leaf path (fuse L) ω v b)
  sources : ∀ v j, Clock.Served (table path L ω j)
    (bank path (fuse L) ω v j) (root path (fuse L) ω v j)
  branch : ∀ v, Executes K r fit (table path L ω) (start K r) (P.compile selectSite)
    (controllerRun path L fit P ω v)
  law : ∀ y, physical path L x fit hk P ω y =
    (Basis.sample path (fuse L) x ω).expect fun v =>
      controllerRun path L fit P ω v (Basis.input hk v) y

theorem scheduled (ω : Ω) : Scheduled path L x fit hk P ω where
  fixed e := ⟨Calendar.strict hk e, Calendar.independent L ω e⟩
  jobs := Calendar.supplied path L x hk ω
  data := Calendar.data_due hk
  work := Calendar.work_due hk K r n
  bell := Calendar.ancilla_time hk
  resets := Calendar.replace_time hk
  devices := assigned path L ω
  seeds := Seed.wired path L ω
  sources := Clock.served path L ω
  branch := Clock.scheduled path L fit P ω
  law _ := rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
