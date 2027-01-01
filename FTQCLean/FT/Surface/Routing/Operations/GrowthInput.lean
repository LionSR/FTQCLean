/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.GrowthClock

/-!
# The old data coordinates of each growth rectangle

The two inlet maps are the embeddings used by the actual
fresh-zero and fresh-plus isometries. Their complements are
new preparations. The incoming qubits occupy the opening
step together with those new coordinates.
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

open Calendar (growStart growth_chain)

abbrev Site (K : ℕ) := Fin K × Bool

def Old : Site K → Type
  | (i, false) => Before i.val
  | (i, true) => First i.val

def inlet : (j : Site K) → Old j ↪ Pin (Seed.Sites K)
  | (i, false) =>
    { toFun q := pins (wide i) (Strip.start (firstScan i) (i.val + 1) (addZeros i q))
      inj' := by
        intro a b h
        have e := (pins (wide i)).injective h
        have g := Sum.inl.inj (Sum.inl.inj (Prod.mk.inj e).1)
        exact (addZeros i).injective (eq_of_heq (Sigma.mk.inj g).2) }
  | (i, true) =>
    { toFun q := pins (tall i) (Strip.start (secondScan i) (i.val + 1) (addPluses i q))
      inj' := by
        intro a b h
        have e := (pins (tall i)).injective h
        have g := Sum.inl.inj (Sum.inl.inj (Prod.mk.inj e).1)
        exact (addPluses i).injective (eq_of_heq (Sigma.mk.inj g).2) }

theorem first (j : Site K) (q : Old j) : (base K).source (inlet j q) := by
  rcases j with ⟨i, _|_⟩
  · exact Part.source part (disjoint K) (i := some (i, false))
      (a := Strip.start (firstScan i) (i.val + 1) (addZeros i q))
      (Strip.input _ _ _)
  exact Part.source part (disjoint K) (i := some (i, true))
    (a := Strip.start (secondScan i) (i.val + 1) (addPluses i q))
    (Strip.input _ _ _)

theorem inlet_time (j : Site K) (q : Old j) : tick (inlet j q) = begins j := by
  rcases j with ⟨i, _|_⟩
  · refine (wide_time i (Strip.start (firstScan i) (i.val + 1) (addZeros i q))).trans ?_
    exact congrArg (growStart i false + ·)
      (PatchWire.entry_time (firstScan i) (i.val + 1) (addZeros i q))
  refine (tall_time i (Strip.start (secondScan i) (i.val + 1) (addPluses i q))).trans ?_
  exact congrArg (growStart i true + ·)
    (PatchWire.entry_time (secondScan i) (i.val + 1) (addPluses i q))

theorem inlet_scan (j : Site K) (q : Old j) :
    ∃ x, (inlet j q).1 = Sum.inl x := by
  rcases j with ⟨i, _|_⟩ <;> exact ⟨_, rfl⟩

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
