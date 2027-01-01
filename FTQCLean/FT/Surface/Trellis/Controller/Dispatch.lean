/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Act
import FTQCLean.FT.Surface.Trellis.Controller.Machine
import FTQCLean.FT.Surface.Timed.Factory.Schedule

/-!
# The decoder on the executed branch

The physical assignment is made on the whole reservation table
prior to any branch. Each memory or surgery slot uses its native
port with the streaming feedback. Distillation includes the two
wired growth stages, available through Seed.Wired.stages.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed (fuse start strike)
open Timed.Calendar (Key idOf)
open Timed.Clock (Executes controllerRun table)

open Sweep.Latency (selectSite)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)
variable (fit : Timed.Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y]
    (P : Logical.Circuit n Y k)

structure Dispatch (ω : Ω) : Prop where
  fixed : ∀ e : Key K r n k, fuse L ω (idOf e) = L ω (idOf e)
  devices : ∀ (v : Stock K r n k) a,
    Recovery (Route.port path (fuse L) ω v a) (strike path L ω a)
  seeds : ∀ (v : Stock K r n k) b,
    Timed.Seed.Wired (Timed.Seed.strike path L ω b) (Route.leaf path (fuse L) ω v b)
  sources : ∀ v j, Timed.Clock.Served (table path L ω j)
    (Timed.bank path (fuse L) ω v j) (Timed.root path (fuse L) ω v j)
  branch : ∀ v, Executes K r fit (table path L ω) (start K r) (P.compile selectSite)
    (controllerRun path L fit P ω v)
  law : ∀ y, physical path L x hk P fit ω y =
    (sample path (fuse L) x ω).expect fun v =>
      controllerRun path L fit P ω v (Basis.input hk v) y

theorem dispatch (ω : Ω) : Dispatch path L x fit hk P ω where
  fixed := Timed.Calendar.independent L ω
  devices v a := recovery (Timed.assigned path L ω v a)
  seeds := Timed.Seed.wired path L ω
  sources := Timed.Clock.served path L ω
  branch := Timed.Clock.scheduled path L fit P ω
  law _ := rfl

namespace Machine

variable {path L x} (A : Machine path L x)

noncomputable def run (ω : Ω) (y : Y) :=
  ∑ w : (sample path (Timed.fuse L) x ω).Tape,
    let v := A.emit ω w
    A.mass ω w * Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v) y

theorem output (ω : Ω) :
    A.run fit hk P ω = physical path L x hk P fit ω := by
  funext y
  unfold run physical Draw.expect
  simp only [A.weights, A.packets]

end Machine

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
