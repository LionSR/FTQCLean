/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Run

/-!
# The network of a particular run

Read the very same tape in the physical law. It fixes a source
for each data, work and resource input. Outputs after the
controller has returned are just capacity reservations.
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
variable {Ω Y : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : A n) (fit : Fits n) (hk : 0 < k) (P : Logical.Circuit n Y k) (ω : Ω)
    (v : (sample path L x fit hk P ω).Tape)

noncomputable def initial := (Supply.draw path (fuse L) x ω).value v.1

noncomputable def tapes : (roots path (fuse L) ω (initial path L x fit hk P ω v)).Tape :=
  v.2.1

noncomputable def trace := (sample path L x fit hk P ω).value v

theorem follows :
    Transcript.Follows (P.compile selectSite) (trace path L x fit hk P ω v) :=
  Transcript.path (P.compile selectSite)
    (program path (fuse L) fit ω (initial path L x fit hk P ω v)
      ((roots path (fuse L) ω (initial path L x fit hk P ω v)).value v.2.1)) v.2.2

noncomputable def net :=
  Chip.wired path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    fit hk (trace path L x fit hk P ω v).1

noncomputable def lane :=
  Chip.lane path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    fit hk (trace path L x fit hk P ω v).1

noncomputable def outlet (j : Fin (8 * k)) :=
  Chip.outlet path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v) j

theorem includes (j : Fin (8 * k)) :
    (outlet path L x fit hk P ω v j).parcel.net.board ⊆ (net path L x fit hk P ω v).board :=
  Chip.contains path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    fit hk (trace path L x fit hk P ω v).1 j

theorem step (j : Fin (8 * k)) (i : Fin (n + 1)) :
    (lane path L x fit hk P ω v).route.contact (j, i) ∈ (net path L x fit hk P ω v).board :=
  Chip.passes path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    fit hk (trace path L x fit hk P ω v).1 j i

theorem installed {j l : Fin (8 * k)} {i : Fin (n + 1)}
    (e : j.val + 1 = l.val) (h : (trace path L x fit hk P ω v).1 j = some (.read i .t)) :
    (lane path L x fit hk P ω v).route.fromPatch (l, i) =
      (outlet path L x fit hk P ω v j).parcel.source :=
  Chip.install path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    fit hk _ e h

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
