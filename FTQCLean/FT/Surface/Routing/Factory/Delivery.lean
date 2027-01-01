/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Feed

/-!
# Arrival at each Bell input

The preallocated square and strip jobs finish exactly one
layer before their consumers. Both the producer and consumer
maps are injective across the full occurrence table.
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

def take : Feed K r n k → Leg K r n k
  | .inl (a, p, b, q) => rowPin a (Row.contact K (side b q) (Route.basis p))
  | .inr (s, p, x) => seedPin n s (Growing.contact x p)

theorem take_unique : Function.Injective (take (K := K) (r := r) (n := n) (k := k)) := by
  rintro (⟨a, p, b, q⟩|⟨z, f, x⟩) (⟨d, s, c, v⟩|⟨y, g, u⟩) h
  · have e := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).1)
    have l := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e.2))
    obtain ⟨rfl, rfl⟩ := PatchWire.side_unique (b := b) (c := c) (q := q) (v := v) l.1
    exact congrArg Sum.inl (Prod.ext e.1 (Prod.ext (Terminal.prep_injective l.2) rfl))
  · exact (Sum.inl_ne_inr (Prod.mk.inj h).1).elim
  · exact (Sum.inr_ne_inl (Prod.mk.inj h).1).elim
  have e := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj h).1))
  have l := Growing.unique_supply (x := x) (y := u) (p := f) (q := g) (Prod.ext e.2 rfl)
  exact congrArg Sum.inr (Prod.ext e.1 (Prod.ext l.2 l.1))

theorem adjacent (d : Feed K r n k) : instant (take d) = instant (give d) + 1 := by
  rcases d with ⟨a, p, b, q⟩|⟨⟨j, u⟩, p, x⟩
  · refine Eq.trans ?_ ((end_time (Job.ancilla a p b) q).trans (Epoch.bell a p b)).symm
    change Epoch.time (.inl (a, (Row.contact K (side b q) (Route.basis p)).1)) = _
    rw [Epoch.port_time]
    exact congrArg (Epoch.begins a + ·) (Offset.load _ (Terminal.prep_stage p))
  rw [give, end_time, job, Epoch.strip]
  change Epoch.time (n := n) (.inr (.inl ((j, u), (Growing.contact x p).1))) = _
  rw [Epoch.seed_time]
  exact congrArg (launch K j + ·) (Growing.loaded x p)

noncomputable def delivery (K r n k : ℕ) : Matching (Leg K r n k) :=
  Matching.pair ⟨give, give_unique⟩ ⟨take, take_unique⟩

theorem delivered (d : Feed K r n k) : (delivery K r n k).edge (give d) (take d) :=
  ⟨d, rfl, rfl⟩

theorem delivery_time (K r n k : ℕ) : (delivery K r n k).timed instant := by
  apply Matching.timed_pair
  exact adjacent

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
