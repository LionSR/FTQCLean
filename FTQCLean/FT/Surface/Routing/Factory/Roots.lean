/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Witness

/-!
# Connecting every root in the global occurrence table

Each factory has its actual tape from the product draw and
retains the addresses used in the timed fault ledger. The
outlet becomes available at the end of the corresponding step.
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

namespace Chip

variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (ω : Ω) (v : Stock K r n k) (u : (roots path (fuse L) ω v).Tape)

noncomputable def outlet (j : Fin (8 * k)) : Outlet (Plant.root K r n j) :=
  Foundry.assemble r (Plant.root K r n j) (panel path (fuse L) ω v j)
    (leaves path (fuse L) ω v j) (u j)

theorem delivery_time (K r : ℕ) (j : Fin (8 * k)) :
    launch K j + duration K r = due K r j :=
  (delivery K r j).trans (contiguous K r j)

noncomputable def allRoots : Roots K r n k where
  make j := (outlet path L ω v u j).parcel.retime (delivery_time K r j)
  inside j := (outlet path L ω v u j).inside.trans (Plant.root_inside K r n j)
  disjoint := disjoint K r n k

variable (fit : Fits n) (hk : 0 < k) (a : Fin (8 * k) → Step (n + 1))

noncomputable def wired := network (allRoots path L ω v u) fit hk a

theorem contains (j : Fin (8 * k)) :
    (outlet path L ω v u j).parcel.net.board ⊆ (wired path L ω v u fit hk a).board :=
  included (allRoots path L ω v u) fit hk a j

noncomputable def lane := pipeline (allRoots path L ω v u) fit hk a

theorem passes (j : Fin (8 * k)) (i : Fin (n + 1)) :
    (lane path L ω v u fit hk a).route.contact (j, i) ∈ (wired path L ω v u fit hk a).board :=
  attached (allRoots path L ω v u) fit hk a j i

theorem install {j l : Fin (8 * k)} {i : Fin (n + 1)}
    (e : j.val + 1 = l.val) (h : a j = some (.read i .t)) :
    (lane path L ω v u fit hk a).route.fromPatch (l, i) =
      (outlet path L ω v u j).parcel.source := by
  rw [(lane path L ω v u fit hk a).next e]
  change (rack (allRoots path L ω v u) j).deliver fit (a j) i = _
  rw [h]
  unfold Rack.deliver
  rw [reload, ite_eq_left rfl]
  rfl

theorem unchanged {j l : Fin (8 * k)} {i : Fin (n + 1)}
    (e : j.val + 1 = l.val) (h : reload (a j) i = none) :
    (lane path L ω v u fit hk a).route.fromPatch (l, i) =
      .inl ((rack (allRoots path L ω v u) j).pairs fit (a j) i) := by
  rw [(lane path L ω v u fit hk a).next e]
  change (rack (allRoots path L ω v u) j).deliver fit (a j) i = _
  unfold Rack.deliver
  rw [h]

end Chip

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
