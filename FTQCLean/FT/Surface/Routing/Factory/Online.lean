/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Continuity
import FTQCLean.FT.Surface.Routing.Wiring.Stationary

/-!
# Online allocation on the actual private tape

Agreement on finished controller responses implies agreement on
present wire names and occupied qubits, even for different physical
fault draws. No matching condition is imposed on later decisions.
The reservation set itself is the same on all branches.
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

namespace PatchWire

open Calendar (Key)

namespace RunLog

open Sweep.Latency (selectSite)
open Transcript (Log)

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k)
    (x : A n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω) (v : Tape path L x hk P ω) (ψ : Ω) (w : Tape path L x hk P ψ)

noncomputable def plan := Wiring.Global.flow (network path L x hk P ω v)

def History (b : ℕ) :=
  Prior path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v ψ w b

theorem stable (a : Leg K r (Pad.width n) k) :
    (plan path L x hk P ω v).used a ↔ (plan path L x hk P ψ w).used a :=
  Wiring.Global.stationary _ _ a

theorem contacts {b : ℕ} (e : History path L x hk P ω v ψ w b) :
    Wiring.Global.Known (network path L x hk P ω v) (network path L x hk P ψ w) b :=
  known path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v ψ w e

theorem causal {b : ℕ} (h : History path L x hk P ω v ψ w b)
    (a : Leg K r (Pad.width n) k) (ha : instant a ≤ b) :
    (plan path L x hk P ω v).wire a = (plan path L x hk P ψ w).wire a :=
  Wiring.Global.causal _ _ (contacts path L x hk P ω v ψ w h) ha

theorem online {b : ℕ} (h : History path L x hk P ω v ψ w b)
    (a : Key K r (Pad.width n) k) (ha : Epoch.time a ≤ b) :
    (plan path L x hk P ω v).layout.qubits a = (plan path L x hk P ψ w).layout.qubits a :=
  Wiring.Global.decisions _ _ (contacts path L x hk P ω v ψ w h) a ha

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
