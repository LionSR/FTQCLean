/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Event

/-!
# Driving the six-patch round with the physical supplies

The startup jobs live on the setup anchor. At each load the
packet and its coordinate convention come from the stored child.
The default packet on other commands uses the line's own zero.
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

namespace Bench

variable (P : Plant K r n k t (d + 1)) (c : Retry) (F : Stored P c)


def startup : Offer K r n k 6 (t + duration K d) where
  source := {
    toFun i := .inr (.inl (P.line c Setup.anchor, .inl i))
    inj' := fun _ _ h => Sum.inl.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2 }
  label _ := Equiv.refl _
  done i := (P.preparation c Setup.anchor (.inr (.inl i))).trans
    (congrArg (t + ·) (Calendar.startup K d c i))

noncomputable def row (j : Fin 1146) : Fin 4 ↪ Port K r n k where
  toFun i := P.line c (.inl ((event j).1, i))
  inj' := fun _ _ e => (Prod.mk.inj (Sum.inl.inj (P.line_injective c e))).2

theorem begins (j : Fin 1146) (i : Fin 4) :
    Epoch.begins (row P c j i) = cut K (t + duration K d) 1146 j := by
  refine (P.begins c (.inl ((event j).1, i))).trans ?_
  change t + duration K d + (Calendar.index (event j).1).val * span (K + 1) = _
  rw [index_event]
  rfl

theorem zone (j : Fin 1146) (i : Fin 4) : Sum.inl (row P c j i) ∈ P.area c none :=
  P.active c (event j).1 i

noncomputable def packet (j : Fin 1146) : Product K r n k :=
  match (event j).2 with
  | none => .inr (.inl (row P c j 0, .inr (.inl (.basis false))))
  | some u => (F.make u).source

noncomputable def label (j : Fin 1146) : Equiv.Perm (Q K) :=
  match (event j).2 with
  | none => Equiv.refl _
  | some u => (F.make u).label

theorem release (j : Fin 1146) :
    ready (packet P c F j) = cut K (t + duration K d) 1146 j + span (K + 1) := by
  rw [packet]
  split
  · exact (Epoch.reset (row P c j 0) (.basis false)).trans
      (congrArg (· + span (K + 1)) (begins P c j 0))
  next u h => exact (F.make u).release.trans (synchronized K d t h)

noncomputable def rack (j : Fin 1146) :
    Rack K r n k 2 (cut K (t + duration K d) 1146 j) where
  port := row P c j
  begins := begins P c j
  packet := packet P c F j
  packetLabel := label P c F j
  release := release P c F j
  fresh i b := by
    rw [packet]
    split
    · exact Sum.inr_ne_inl
    next u _ =>
      exact Parcel.outside ((P.apart c (Option.some_ne_none u)).mono_left (F.inside u))
        (zone P c j i) b

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
