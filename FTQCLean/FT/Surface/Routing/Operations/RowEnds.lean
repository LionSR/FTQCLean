/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Row

/-!
# The open pins of a physical operation row

Data enter at the scan's first step. Bell ancillas enter only
after the scan, and the output pin is the physical feedback
or destructive detector at the end of the protected period.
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

def contact (K : ℕ) (q : Patches (K + 1)) (p : Pulse) : Pin (Local K) :=
  (.inr (.inr (q, p)), false)

theorem input (K : ℕ) (s a : Bool) (q : Patches (K + 1)) :
    (edges K s).source (newInput a q, false) :=
  (timed K s).first (PatchWire.new_time a q)

theorem supply (K : ℕ) (s : Bool) (q : Patches (K + 1)) (p : Bool) :
    (edges K s).source (contact K q (Route.basis p)) := by
  refine Matching.source.add ?_ (Matching.pair_in ?_) (available K s)
  · exact right_in _ (right_in _ (Terminal.supply q p))
  intro i e
  exact Terminal.prep_ne p (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj e).1))).2.symm

theorem output (K : ℕ) (s : Bool) (q : Patches (K + 1)) :
    (edges K s).sink (contact K q .feedback) :=
  (timed K s).last (fun x => (Calendar.localTime x.1).isLt)

theorem consume (K : ℕ) (s : Bool) (q : Patches (K + 1)) :
    (edges K s).sink (contact K q .readX) ∧ (edges K s).sink (contact K q .readZ) := by
  have dis (p : Pulse) (i : Patches (K + 1)) : leave K s i ≠ contact K q p := by
    intro e
    cases s
    · exact Sum.inl_ne_inr (Prod.mk.inj e).1
    exact Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj e).1)
  exact ⟨Matching.sink.add (right_out _ (right_out _ (Terminal.readX q)))
      (Matching.pair_out (dis _)) (available K s),
    Matching.sink.add (right_out _ (right_out _ (Terminal.readZ q)))
      (Matching.pair_out (dis _)) (available K s)⟩

end Row

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
