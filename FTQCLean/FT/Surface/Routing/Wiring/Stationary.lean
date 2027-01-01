/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Causal

/-!
# The reserved operand set never depends on future choices

Branching changes handoffs and hence physical wire names. It
cannot introduce additional locations or second operands. A
first pin is always occupied. Where a second pin might be passed
to a later operation it is already live in its local circuit.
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

variable (H : Network K r n k)

theorem local_endpoints {a b : Leg K r n k} (e : (base (mode G)).edge a b) :
    (flow H).used a ∧ (flow H).used b := by
  rcases e with ⟨i|s|j, x, y, rfl, rfl, g⟩
  · change Pin (Local K) at x y
    change (Row.edges K (mode G i)).edge x y at g
    rcases g with f|⟨q, rfl, rfl⟩
    · exact (flow H).connected (row_link H i (a := x) (b := y) (Or.inl f))
    refine ⟨?_, occupied H _⟩
    change (flow H).used (rowPin i (Row.leave K (mode G i) q))
    cases mode G i <;> exact occupied H _
  · exact (flow H).connected (local_link H (Part.link _ (separate (mode H))
      (i := .inr (.inl s)) (a := x) (b := y) g))
  exact (flow H).connected (local_link H (Part.link _ (separate (mode H))
    (i := .inr (.inr j)) (a := x) (b := y) g))

theorem endpoints {a b : Leg K r n k} (e : (flow G).link a b) :
    (flow H).used a ∧ (flow H).used b := by
  rcases e with (h|h)|⟨⟨x, q⟩, rfl, rfl⟩
  · exact local_endpoints G H h
  · exact (flow H).connected (Or.inl (Or.inr h))
  exact ⟨product_used H x.val.src q, occupied H _⟩

theorem included {a : Leg K r n k} (h : (flow G).used a) : (flow H).used a := by
  by_contra z
  rcases h with f|p|p
  · exact f.elim
  · exact p fun _ e => z (endpoints G H e).2
  exact p fun _ e => z (endpoints G H e).1

theorem stationary (a : Leg K r n k) : (flow G).used a ↔ (flow H).used a :=
  ⟨included G H, included H G⟩

theorem decisions {t : ℕ} (h : Known G H t) (x : Key K r n k) (hx : Epoch.time x ≤ t) :
    (flow G).layout.qubits x = (flow H).layout.qubits x := by
  ext q
  rw [Flow.uses, Flow.uses]
  apply exists_congr
  intro b
  rw [stationary G H, causal G H (a := (x, b)) h hx]

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
