/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.SeedCover
import FTQCLean.FT.Surface.Routing.Operations.Jobs

/-!
# Operands of the preparation jobs

Every check occurrence is occupied, even on a reserved job whose
output will be discarded. At the last Y layer an orbit of size two
is a single occurrence with two incoming wires.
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

namespace Preparation

open PatchWire (finish foldEnd)
open Calendar (extraBeat)

variable {m : ℕ} {A B : Type}

theorem lead (i : Fold.Site m) : (folded m).live (.inr i, false) := by
  have h := Matching.arrival (applied i.val)
  change (folded m).live (.inr (Fold.owner i.val), decide (¬ Fold.lead i.val)) at h
  simpa [Fold.left i, i.property] using h

theorem paired (i : Fold.Site m) (h : i.val ≠ Fold.tau m i.val) :
    (folded m).live (.inr i, true) := by
  have g : ¬ Fold.lead (Fold.tau m i.val) := by
    intro a
    have e := (Fold.left ⟨_, a⟩).symm.trans
      ((Fold.same i.val).trans (Fold.left i))
    exact h (congrArg Subtype.val e.symm)
  have l := Matching.arrival (applied (Fold.tau m i.val))
  change (folded m).live
    (.inr (Fold.owner (Fold.tau m i.val)), decide (¬ Fold.lead (Fold.tau m i.val))) at l
  simpa [Fold.same, Fold.left i, g] using l

theorem occupied (b : Kind) (x : (b.prepare m).Event) : (squareEdges m b).live (x, false) := by
  cases b
  · exact Extraction.cover (square m).R x
  change Fold.Event m at x
  rcases x with e|i
  · exact Matching.live.add (left_live _ (Extraction.cover (square m).R e)) (available m)
  exact lead i

theorem cover (j : Job K A B) (e : (Job.circuit j).Event) :
    (edges j).live (e, false) := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩
  · exact occupied (m := K + 1) (purpose x) e
  · exact Extraction.cover (Job.wide i).R e
  exact Extraction.cover (Job.tall i).R e

end Preparation

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
