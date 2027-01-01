/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Coupling

/-!
# Recovery or merged scan followed by Bell operations

The reservation table has two distinct extraction regions.
Only the chosen scan supplies the data inputs of the common
terminal. For surgery the bridge coordinates end at their wait.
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

namespace Row

open Bell (Pulse)
open Memory.Extraction (pairRound)
open PatchWire (newInput)

noncomputable def tick (a : Pin (Local K)) := (Calendar.localTime a.1).val

noncomputable def base (K : ℕ) : Matching (Pin (Local K)) :=
  both (Extraction.scanEdges (pairRound (K + 1)) (K + 1))
    (both (Extraction.scanEdges (Merged.checks (K + 1)) (K + 1))
      (Terminal.edges (Patches (K + 1))))

theorem base_timed (K : ℕ) : (base K).timed tick :=
  timed_both (Extraction.timed (pairRound (K + 1)) (K + 1))
    (timed_both (Extraction.timed (Merged.checks (K + 1)) (K + 1))
      (Terminal.timed _ (K + 1)))

def leave (K : ℕ) : Bool → Patches (K + 1) ↪ Pin (Local K)
  | false =>
    ⟨fun q => (.inl (.inr q), false),
      fun _ _ e => Sum.inr.inj (Sum.inl.inj (Prod.mk.inj e).1)⟩
  | true =>
    ⟨fun q => (.inr (.inl (.inr (.inl q))), false),
      fun _ _ e => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj e).1)))⟩

def enter (K : ℕ) : Patches (K + 1) ↪ Pin (Local K) :=
  ⟨fun q => (.inr (.inr (q, .waitInput)), false),
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj e).1))).1⟩

def bridge (K : ℕ) (s : Bool) := Matching.pair (leave K s) (enter K)

theorem available (K : ℕ) (s : Bool) : (base K).disjoint (bridge K s) := by
  apply Matching.disjoint_pair
  · intro q
    cases s
    · exact left_out _ (Extraction.finish (pairRound (K + 1)) (K + 1) q)
    exact right_out _ (left_out _ (Extraction.finish (Merged.checks (K + 1)) (K + 1) (.inl q)))
  intro q
  exact right_in _ (right_in _ (Terminal.data q))

noncomputable def edges (K : ℕ) (s : Bool) := (base K).add (bridge K s) (available K s)

theorem transfer (K : ℕ) (s : Bool) (q : Patches (K + 1)) :
    (edges K s).edge (leave K s q) (enter K q) :=
  Or.inr ⟨q, rfl, rfl⟩

theorem ontime (K : ℕ) (s : Bool) (q : Patches (K + 1)) :
    tick (leave K s q) + 1 = scan (K + 1) := by
  cases s
  · exact Offset.last_scan (T := K + 1) (pairRound (K + 1)) q
  exact Offset.last_scan (T := K + 1) (Merged.checks (K + 1)) (.inl q)

theorem enter_time (K : ℕ) (q : Patches (K + 1)) :
    tick (enter K q) = scan (K + 1) :=
  Offset.load .waitInput rfl

theorem connection (K : ℕ) (s : Bool) : (bridge K s).timed tick := by
  apply Matching.timed_pair
  intro q
  exact (enter_time K q).trans (ontime K s q).symm

theorem timed (K : ℕ) (s : Bool) : (edges K s).timed tick :=
  (base_timed K).add (connection K s) (available K s)

end Row

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
