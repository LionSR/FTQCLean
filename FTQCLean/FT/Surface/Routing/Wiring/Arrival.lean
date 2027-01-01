/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Paths

/-!
# End to end physical paths of a delivered register coordinate

The incoming data terminates at X readout and the plus supply
at Z readout. The surviving carrier comes from the zero supply.
This accounts for relabelling at a folded or transposed handoff
without accidentally carrying the measured wire into the next row.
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

def pulse (a : PatchWire.Port K r n k × Bool) (q : Q K) (p : Bell.Pulse) :=
  rowPin a.1 (Row.contact K (side a.2 q) p)

noncomputable def source (a : PatchWire.Port K r n k × Bool) (q : Q K) (p : Bool) :=
  give (.inl (a.1, p, a.2, q))

theorem measured (a : PatchWire.Port K r n k × Bool) (q : Q K) :
    (flow G).Chain (inlet a (mode G a.1) q) (pulse a q .readX) := by
  let u := side a.2 q
  have h := data_path G a.1 u
  have e := row_link G a.1 (Row.transfer K (mode G a.1) u)
  exact (h.tail e).trans (bell_path G a.1 u .data)

theorem through (c : Cable K r n k) (h : c ∈ G.board) (q : Q K) :
    (flow G).Chain (emit c.src q) (pulse c.dst (c.rename q) .readX) := by
  have p := measured G c.dst (c.rename q)
  rw [agrees G c h] at p
  exact p.head (contact G c h q)

theorem plus (a : PatchWire.Port K r n k × Bool) (q : Q K) :
    (flow G).Chain (source a q true) (pulse a q .readZ) :=
  (bell_path G a.1 (side a.2 q) .plus).head (supply_link G (.inl (a.1, true, a.2, q)))

theorem zero (a : PatchWire.Port K r n k × Bool) (q : Q K) :
    (flow G).Chain (source a q false) (emit (.inl a) q) :=
  (bell_path G a.1 (side a.2 q) .output).head (supply_link G (.inl (a.1, false, a.2, q)))

theorem delivered_pair (c : Cable K r n k) (h : c ∈ G.board) (q : Q K) :
    let a := c.dst
    let v := c.rename q
    (flow G).Chain (emit c.src q) (pulse a v .readX) ∧
    (flow G).retires (pulse a v .readX) ∧
    (flow G).Chain (source a v true) (pulse a v .readZ) ∧
    (flow G).retires (pulse a v .readZ) ∧
    (flow G).Chain (source a v false) (emit (.inl a) v) ∧
    ((flow G).retires (emit (.inl a) v) ↔ ∀ u ∈ G.board, u.src ≠ .inl a) := by
  intro a v
  exact ⟨through G c h q, terminal G a.1 (side a.2 v) _ (Or.inl rfl), plus G a v,
    terminal G a.1 (side a.2 v) _ (Or.inr rfl), zero G a v, retirement G _ _⟩

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
