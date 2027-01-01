/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Exits

/-!
# Every factory and reset result is delivered or retired

The second leg of a bare CNOT or folded CZ remains an actual
product even when no consumer is selected. The equivalence below
therefore applies equally to discarded and delivered packets.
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

theorem magic (s : Seeds r k) (q : Q K) :
    (flow G).used (emit (.inr (.inr s)) q) := by
  cases K with
  | zero =>
    refine seed_live G (i := s) (a := PatchWire.leaf 0 q) ?_
    refine Matching.live.add ?_ (Growing.available 0)
    exact Part.live _ (Growing.disjoint 0) (i := none) (a := PatchWire.raw 4 q)
      (Encoder.live q 5)
  | succ K => exact occupied G _

theorem prepared_end (b : Kind) (q : SurfaceQubit (K + 1)) :
    (Preparation.squareEdges (K + 1) b).live (PatchWire.finish (K + 1) b q) := by
  cases b
  · exact Extraction.cover (square (K + 1)).R (.inr q)
  exact Matching.arrival (Preparation.applied q)

theorem product_used (x : Product K r n k) (q : Q K) : (flow G).used (emit x q) := by
  rcases x with ⟨a, b⟩|⟨a, e⟩|s
  · exact occupied G _
  · exact job_live G (j := Job.extra a e)
      (a := PatchWire.finish (K + 1) (purpose (.inr e)) q)
      (prepared_end (purpose (.inr e)) q)
  exact magic G s q

theorem retirement (x : Product K r n k) (q : Q K) :
    (flow G).retires (emit x q) ↔ ∀ c ∈ G.board, c.src ≠ x :=
  complete G x q (product_used G x q)

theorem terminal (i : PatchWire.Port K r n k) (q : Patches (K + 1)) (p : Bell.Pulse)
    (h : p = .readX ∨ p = .readZ) :
    (flow G).retires (rowPin i (Row.contact K q p)) := by
  refine retired G (occupied G _)
    (Part.sink _ (separate (mode G)) (i := .inl i) (a := Row.contact K q p) ?_) ?_ ?_
  · rcases h with rfl|rfl
    · exact (Row.consume K _ q).1
    exact (Row.consume K _ q).2
  · rintro (⟨a, b, c, u⟩|d) e <;> exact Sum.inr_ne_inl (Prod.mk.inj e).1
  intro x _ v e
  generalize x.src = y at e
  rcases y with ⟨a, b⟩|⟨a, z⟩|s
  · have l := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)).2
    have u := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj l))).2
    rcases h with rfl|rfl <;> contradiction
  · exact Sum.inr_ne_inl (Prod.mk.inj e).1
  exact Sum.inr_ne_inl (Prod.mk.inj e).1

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
