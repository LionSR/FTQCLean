/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Coupling

/-!
# One rectangular growth operation

The full data rectangle is recovered. Every closing wait is
followed immediately by its corresponding Bell input. There
is no retired seam on either orientation of the rectangle.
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

namespace Strip

open Memory.Extraction (Round)
open Bell (Pulse)

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X) (T : ℕ)

noncomputable def tick (a : Pin (Occurrence R P T)) :=
  (Offset.index R T a.1).val

noncomputable def base : Matching (Pin (Occurrence R P T)) :=
  both (Extraction.scanEdges R T) (Terminal.edges P)

theorem base_timed : (base R T).timed (tick R T) :=
  timed_both (Extraction.timed R T) (Terminal.timed P T)

def leave : P ↪ Pin (Occurrence R P T) :=
  ⟨fun q => (.inl (.inr q), false),
    fun _ _ e => Sum.inr.inj (Sum.inl.inj (Prod.mk.inj e).1)⟩

def enter : P ↪ Pin (Occurrence R P T) :=
  ⟨fun q => (.inr (q, .waitInput), false),
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).1)).1⟩

def bridge := Matching.pair (leave R T) (enter R T)

theorem available : (base R T).disjoint (bridge R T) := by
  apply Matching.disjoint_pair
  · exact fun q => left_out _ (Extraction.finish R T q)
  exact fun q => right_in _ (Terminal.data q)

noncomputable def edges := (base R T).add (bridge R T) (available R T)

theorem transfer (q : P) : (edges R T).edge (leave R T q) (enter R T q) :=
  Or.inr ⟨q, rfl, rfl⟩

theorem timed : (edges R T).timed (tick R T) :=
  (base_timed R T).add (Matching.timed_pair (p := leave R T) (q := enter R T)
    fun q => (Offset.last_scan (T := T) R q).symm) (available R T)

def start (q : P) : Pin (Occurrence R P T) := (.inl (PatchWire.enter R T q), false)

def contact (q : P) (p : Pulse) : Pin (Occurrence R P T) := (.inr (q, p), false)

theorem input (q : P) : (edges R T).source (start R T q) :=
  (timed R T).first (PatchWire.entry_time R T q)

theorem supply (q : P) (p : Bool) : (edges R T).source (contact R T q (Route.basis p)) := by
  refine Matching.source.add (right_in _ (Terminal.supply q p))
    (Matching.pair_in ?_) (available R T)
  intro i e
  exact Terminal.prep_ne p (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).1)).2.symm

theorem output (q : P) : (edges R T).sink (contact R T q .feedback) :=
  (timed R T).last (fun x => (Offset.index R T x.1).isLt)

end Strip

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
