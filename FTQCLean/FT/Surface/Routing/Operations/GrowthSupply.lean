/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Growth

/-!
# Prepared Bell inputs of a seed

Each phase of growth consumes one plus and one zero rectangle
at the beginning of its own Bell terminal. Neither address can
be an old coordinate passed in from a preceding rectangle.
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

def contact (x : Seed.Output K) (p : Bool) : Pin (Seed.Sites K) :=
  (.inr (x, Route.basis p), false)

def side : Seed.Output K → Bool
  | ⟨_, .inl _⟩ => false
  | ⟨_, .inr _⟩ => true

theorem supply_base (x : Seed.Output K) (p : Bool) : (base K).source (contact x p) := by
  rcases x with ⟨i, q|q⟩
  · exact Part.source part (disjoint K) (i := some (i, false))
      (a := Strip.contact (firstScan i) (i.val + 1) q (Route.basis p))
      (Strip.supply _ _ q p)
  exact Part.source part (disjoint K) (i := some (i, true))
    (a := Strip.contact (secondScan i) (i.val + 1) q (Route.basis p))
    (Strip.supply _ _ q p)

theorem supply (x : Seed.Output K) (p : Bool) : (edges K).source (contact x p) := by
  refine Matching.source.add (supply_base x p) ?_ (available K)
  apply Matching.pair_in
  intro i e
  obtain ⟨z, hz⟩ := inlet_scan i.1 i.2
  exact Sum.inl_ne_inr (hz.symm.trans (Prod.mk.inj e).1)

theorem loaded (x : Seed.Output K) (p : Bool) :
    tick (contact x p) = Calendar.strip x.1 (side x) := by
  rcases x with ⟨i, q|q⟩
  · exact congrArg (Calendar.growStart i false + ·)
      (Offset.load (T := i.val + 1) _ (Terminal.prep_stage p))
  exact congrArg (Calendar.growStart i true + ·)
    (Offset.load (T := i.val + 1) _ (Terminal.prep_stage p))

theorem unique_supply {x y : Seed.Output K} {p q : Bool}
    (h : contact x p = contact y q) : x = y ∧ p = q := by
  obtain ⟨e, g⟩ := Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).1)
  exact ⟨e, Terminal.prep_injective g⟩

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
