/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.GrowthOutput

/-!
# Handoffs throughout the complete seed

The distinct growth deadlines separate the contacts between
stages. This includes the case of zero growth, where the raw
encoder itself releases the five terminal wires.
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

namespace Growing

open Relay.Ledger.Growth (First Second Before)
open Expansion.Lines (addZeros addPluses)
open Seed (firstScan secondScan)
open Bell (Pulse)

abbrev Carry (K : ℕ) := Σ j : Site K, Old j

def arrive (K : ℕ) : Carry K ↪ Pin (Seed.Sites K) where
  toFun x := inlet x.1 x.2
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have eq := (inlet_time i a).symm.trans ((congrArg tick h).trans (inlet_time j b))
    obtain rfl := unique eq
    exact congrArg (Sigma.mk i) ((inlet i).injective h)

noncomputable def depart (K : ℕ) : Carry K ↪ Pin (Seed.Sites K) where
  toFun x := outlet x.1 x.2
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have eq := (outlet_time i a).symm.trans
      ((congrArg (fun p => tick p + 1) h).trans (outlet_time j b))
    obtain rfl := unique eq
    exact congrArg (Sigma.mk i) ((outlet i).injective h)

noncomputable def move (K : ℕ) := Matching.pair (depart K) (arrive K)

theorem available (K : ℕ) : (base K).disjoint (move K) :=
  Matching.disjoint_pair (p := depart K) (q := arrive K)
    (fun x => last x.1 x.2) (fun x => first x.1 x.2)

noncomputable def edges (K : ℕ) := (base K).add (move K) (available K)

theorem transfer (j : Site K) (q : Old j) : (edges K).edge (outlet j q) (inlet j q) :=
  Or.inr ⟨⟨j, q⟩, rfl, rfl⟩

theorem move_time (K : ℕ) : (move K).timed tick := by
  apply Matching.timed_pair
  intro x
  exact (inlet_time x.1 x.2).trans (outlet_time x.1 x.2).symm

theorem timed (K : ℕ) : (edges K).timed tick :=
  (base_time K).add (move_time K) (available K)

theorem finished (q : SurfaceQubit (K + 1)) :
    (edges K).sink (PatchWire.leaf K q) := by
  apply (timed K).last
  intro x
  change Calendar.seedTime x.1 < Calendar.seedTime (PatchWire.leaf K q).1 + 1
  rw [PatchWire.leaf_time, ← duration_leaf]
  exact Calendar.in_seed x.1

theorem born (K : ℕ) (q : Raw.Wire) :
    (edges K).source (pins (initial K) (.inl (.inl q), false)) := (timed K).first rfl

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
