/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Round

/-!
# The installed child drives the next instruction

The target of a load goes to the following step in this same
round. This is a physical packet handoff including the coordinate
map. The source is the right output of the last standby pair.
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


variable (a : Fin 1146 → Step 6)

def Loads (a : Fin 1146 → Step 6) := ∀ u, a (loadIndex u) = some (.read 0 .t)

noncomputable def following (u : QRM15Point) : Fin 1146 :=
  ⟨(loadIndex u).val + 1, after_load u⟩

theorem receives (h : Loads a) (u : QRM15Point) :
    (pipeline P c F a).route.fromPatch (following u, 0) = (F.make u).source := by
  rw [(pipeline P c F a).next (j := loadIndex u) (l := following u) rfl]
  change (rack P c F (loadIndex u)).deliver rfl (a (loadIndex u)) 0 = _
  rw [h, Rack.deliver]
  change packet P c F (loadIndex u) = _
  rw [packet, loaded]

theorem convention (h : Loads a) (u : QRM15Point) :
    ((pipeline P c F a).after (loadIndex u)).label 0 = (F.make u).label := by
  change (rack P c F (loadIndex u)).rename rfl (a (loadIndex u)) 0 = _
  rw [h, Rack.rename]
  change label P c F (loadIndex u) = _
  rw [label, loaded]

theorem held_source (A : Children P c) (h : Loads a) (u : QRM15Point) :
    (pipeline P c (store P c A) a).route.fromPatch (following u, 0) =
      Standby.kept P c u :=
  receives P c (store P c A) a h u

theorem different : Function.Injective following := by
  intro u v h
  have eq : loadIndex u = loadIndex v :=
    Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  exact (Prod.mk.inj (Sum.inl.inj (Calendar.index_unique eq))).1

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
