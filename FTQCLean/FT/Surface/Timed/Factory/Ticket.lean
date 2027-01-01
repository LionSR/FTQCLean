/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Executes

/-!
# Controller reservations from the global physical draw

Slots are fixed before any outcomes or faults. Every bank and every
supply law in the concurrent controller is connected to the indexed
positions of that same draw.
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

namespace Clock

variable (ω : Ω) (v : Stock K r n k)

noncomputable def table (j : Fin (8 * k)) : Reservation K r (n / 2) where
  slot := j
  patch i := strike path L ω (.inl (reserve K r n k (j, i)))
  factory := markers path L ω j
  seed := sources path L ω j

theorem served (j : Fin (8 * k)) :
    Served (table path L ω j) (bank path (fuse L) ω v j) (root path (fuse L) ω v j) := by
  obtain ⟨b, h, _⟩ := arrives path L ω v j
  exact ⟨fun _ => assigned path L ω v _, b, h⟩

noncomputable def controllerRun : Result (n + 1) K Y :=
  online fit (P.compile selectSite) (bank path (fuse L) ω v) (root path (fuse L) ω v)

theorem scheduled :
    Executes K r fit (table path L ω) (start K r) (P.compile selectSite)
      (controllerRun path L fit P ω v) :=
  executes fit _ _ _ _ _ (served path L ω v) (fun _ => rfl)

theorem all_steps (ψ : SurfReg (n + 1) (K + 1) → ℂ) (y : Y) :
    (roots path (fuse L) ω v).expect
      (fun R => (P.compile selectSite).eval (program path (fuse L) fit ω v R) ψ y) =
      controllerRun path L fit P ω v ψ y :=
  simultaneous_eq fit _ (bank path (fuse L) ω v) (root path (fuse L) ω v)
    (fun i => ((served path L ω v i).patches 0).reset) ψ y

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
