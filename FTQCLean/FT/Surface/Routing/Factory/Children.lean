/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Release

/-!
# The fifteen delivered children of a retry

Each subtree returns its own outlet. Passing it through exactly
the prescribed hold produces a simultaneous collection of
disjoint paths with the original physical addresses.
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

open Relay.Tree (slot child)

variable {d t : ℕ}

structure Outlet (P : Plant K r n k t d) where
  parcel : Parcel K r n k (t + duration K d)
  inside : parcel.net.region ⊆ P.region

namespace Bench

variable (P : Plant K r n k t (d + 1)) (c : Retry)

abbrev Children := ∀ u, Outlet (P.sub c u)

noncomputable def deadline (K d t : ℕ) (u : QRM15Point) :=
  t + duration K d + Hold.delay u * span (K + 1)

abbrev Stored :=
  Pool K r n k QRM15Point (deadline K d t) (fun u => P.area c (some u))

noncomputable def store (A : Children P c) : Stored P c where
  make u := Standby.held P c u (A u).parcel (A u).inside
  inside u := Standby.inside P c u (A u).parcel (A u).inside
  disjoint := fun {_ _} ne => P.apart c (mt Option.some.inj ne)

theorem partition (F : Stored P c) : Disjoint F.all.region (P.area c none) :=
  F.apart_from fun _ => P.apart c (Option.some_ne_none _)

theorem attached (A : Children P c) (u : QRM15Point) :
    (A u).parcel.net.board ⊆ (store P c A).all.board :=
  fun _ hx => Set.mem_iUnion.mpr ⟨u, Standby.earlier P c u (A u).parcel (A u).inside hx⟩

theorem covered (A : Children P c) (u : QRM15Point) (i : Fin (Hold.delay u)) (b : Bool) :
    (Standby.links P c u (A u).parcel (A u).inside).contact (i, b) ∈
      (store P c A).all.board :=
  Set.mem_iUnion.mpr ⟨u, Standby.waiting P c u (A u).parcel (A u).inside i b⟩

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
