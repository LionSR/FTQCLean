/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Internal
import FTQCLean.FT.Surface.Routing.Resources.Annotated

/-!
# Assembling all physical connections for one measured history

The scan choice of a port agrees on both patches. All selected
cross-block links are adjacent on the same clock as the local
gate and idle wires. The unselected scan's region remains
reserved, with no delivery to the common Bell terminal.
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

namespace Wiring

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

open PatchWire (Network Cable)

variable (G : Network K r n k)

noncomputable def mode (a : PatchWire.Port K r n k) : Bool := by
  classical
  exact decide (∃ x ∈ G.board, x.dst.1 = a ∧ x.surgery)

theorem agrees (x : Cable K r n k) (h : x ∈ G.board) : mode G x.dst.1 = x.surgery := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [mode, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, e, g⟩
    exact (G.uniform x h y hy e.symm).trans g
  exact fun g => ⟨x, h, rfl, g⟩

noncomputable def patch : Matching (Leg K r n k) :=
  Matching.pair G.safe.all.wires.left G.safe.all.wires.right

theorem patch_time : (patch G).timed instant :=
  Matching.timed_pair G.safe.all.wires.adjacent

theorem open_pins : (internal (mode G)).disjoint (patch G) := by
  apply Matching.disjoint_pair
  · rintro ⟨x, q⟩
    exact sender _ x.val.src q
  rintro ⟨x, q⟩
  exact receiver _ x.val.dst x.val.surgery (x.val.rename q)

noncomputable def edges := (internal (mode G)).add (patch G) (open_pins G)

theorem adjacent_all : (edges G).timed instant :=
  (internal_time _).add (patch_time G) (open_pins G)

noncomputable def flow := (edges G).toFlow (adjacent_all G) (fun _ => False)

theorem local_link {a b : Leg K r n k} (h : (base (mode G)).edge a b) :
    (flow G).link a b := Or.inl (Or.inl h)

theorem supply_link (d : Feed K r n k) : (flow G).link (give d) (take d) :=
  Or.inl (Or.inr (delivered d))

theorem contact (x : Cable K r n k) (h : x ∈ G.board) (q : Q K) :
    (flow G).link (emit x.src q) (inlet x.dst x.surgery (x.rename q)) :=
  Or.inr ⟨(⟨x, h⟩, q), rfl, rfl⟩

theorem handoff (x : Cable K r n k) (h : x ∈ G.board) (q : Q K) :
    (flow G).wire (emit x.src q) = (flow G).wire (inlet x.dst x.surgery (x.rename q)) :=
  ((flow G).handoff (contact G x h q)).symm

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
