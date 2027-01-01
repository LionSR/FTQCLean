/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Fold

/-!
# Every physical preparation job

The same construction includes input, work, reset and fallback
jobs, Bell ancillas and both rectangular shapes of every
growth stage. All final gates end at their assigned cost.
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

open Relay.Ledger.Growth (First Second)

noncomputable def edges : (j : Job K A B) → Matching (Pin (Job.circuit j).Event)
  | .inl (_, x) => squareEdges (K + 1) (purpose x)
  | .inr (_, i, _, false) =>
    Extraction.scanEdges (Job.wide i).R (Fintype.card (First i.val))
  | .inr (_, i, _, true) =>
    Extraction.scanEdges (Job.tall i).R (Fintype.card (Second i.val))

noncomputable def tick (j : Job K A B) (x : Pin (Job.circuit j).Event) :=
  (Calendar.jobTime j x.1).val

theorem timed (j : Job K A B) : (edges j).timed (tick j) := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩
  · exact square_time (K + 1) (purpose x)
  · exact Extraction.timed (Job.wide i).R (Fintype.card (First i.val))
  exact Extraction.timed (Job.tall i).R (Fintype.card (Second i.val))

noncomputable def output : (j : Job K A B) → Job.Shape j ↪ Pin (Job.circuit j).Event
  | .inl (_, x) => finish (K + 1) (purpose x)
  | .inr (_, i, _, false) =>
    ⟨fun q => ((Job.wide i).last q, false), fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1⟩
  | .inr (_, i, _, true) =>
    ⟨fun q => ((Job.tall i).last q, false), fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1⟩

theorem finish_time (j : Job K A B) (q : Job.Shape j) :
    tick j (output j q) + 1 = Calendar.cost j := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩
  · exact PatchWire.finish_time (purpose x) q
  · rw [Calendar.cost, Calendar.extra, add_zero]
    exact Offset.last_scan (T := Fintype.card (First i.val)) (Job.wide i).R q
  rw [Calendar.cost, Calendar.extra, add_zero]
  exact Offset.last_scan (T := Fintype.card (Second i.val)) (Job.tall i).R q

theorem released (j : Job K A B) (q : Job.Shape j) : (edges j).sink (output j q) := by
  apply (timed j).last
  intro x
  rw [finish_time]
  exact (Calendar.jobTime j x.1).isLt

end Preparation

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
