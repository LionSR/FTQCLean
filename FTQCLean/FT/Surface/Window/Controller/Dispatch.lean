/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Wired
import FTQCLean.FT.Surface.Timed.Factory.Schedule

/-!
# Timed controller and clocked supply

The physical controller draws the new blocks on the unchanged
alphabet. Its native ports, seed circuits, distillation calendar and
layer execution certificates work uniformly in those blocks.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed (fuse start Assigned strike)
open Timed.Calendar (Key idOf supply)
open Timed.Clock (Executes controllerRun table)

open Sweep.Latency (selectSite)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)
variable (fit : Timed.Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y]
    (P : Logical.Circuit n Y k)

structure Dispatch (ω : Ω) : Prop where
  fixed : ∀ e : Key K r n k, fuse L ω (idOf e) = L ω (idOf e)
  jobs : ∀ j, Installed (K + 2) (Timed.Calendar.cost j) (supply path L ω j)
    (source path (fuse L) x ω j)
  devices : ∀ (v : Stock K r n k) a,
    Assigned (Route.port path (fuse L) ω v a) (strike path L ω a)
  seeds : ∀ (v : Stock K r n k) b,
    Timed.Seed.Wired (Timed.Seed.strike path L ω b) (Route.leaf path (fuse L) ω v b)
  sources : ∀ v j, Timed.Clock.Served (table path L ω j)
    (Timed.bank path (fuse L) ω v j) (Timed.root path (fuse L) ω v j)
  branch : ∀ v, Executes K r fit (table path L ω) (start K r) (P.compile selectSite)
    (controllerRun path L fit P ω v)
  law : ∀ y, physical path L x fit hk P ω y =
    (sample path (fuse L) x ω).expect fun v =>
      controllerRun path L fit P ω v (Basis.input hk v) y

theorem dispatch (ω : Ω) : Dispatch path L x fit hk P ω where
  fixed := Timed.Calendar.independent L ω
  jobs := supplied path L x ω
  devices := Timed.assigned path L ω
  seeds := Timed.Seed.wired path L ω
  sources := Timed.Clock.served path L ω
  branch := Timed.Clock.scheduled path L fit P ω
  law _ := rfl

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
