/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Coupling

/-!
# The final physical gates of a folded Y preparation

Every data coordinate passes directly from its closing location
to its S gate or to the appropriate operand of its shared CZ.
These addresses use the same involution and marks as the
folded preparation in the timed physical law.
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

def size (m : ℕ) := Fintype.card (SurfaceQubit m)

noncomputable def close (m : ℕ) : SurfaceQubit m ↪ Pin (Fold.Event m) :=
  ⟨fun q => (.inl ((square m).last q), false),
    fun _ _ e => Sum.inr.inj (Sum.inl.inj (Prod.mk.inj e).1)⟩

noncomputable def endpoint (m : ℕ) : SurfaceQubit m ↪ Pin (Fold.Event m) :=
  (foldEnd m).trans right

noncomputable def base (m : ℕ) : Matching (Pin (Fold.Event m)) :=
  both (Extraction.scanEdges (square m).R (size m)) (Matching.empty _)

noncomputable def fold (m : ℕ) := Matching.pair (close m) (endpoint m)

theorem available (m : ℕ) : (base m).disjoint (fold m) := by
  apply Matching.disjoint_pair
  · exact fun q => left_out _ (Extraction.finish (square m).R (size m) q)
  exact fun q => right_in _ (a := foldEnd m q) (G := Matching.empty _) (fun _ h => h.elim)

noncomputable def folded (m : ℕ) := (base m).add (fold m) (available m)

noncomputable def time (m : ℕ) (b : Kind) (e : Pin (b.prepare m).Event) :=
  (Calendar.kindTime m b e.1).val

theorem fold_time (m : ℕ) : (fold m).timed (time m .y) := by
  apply Matching.timed_pair
  intro q
  exact (Offset.last_scan (T := size m) (square m).R q).symm

theorem folded_time (m : ℕ) : (folded m).timed (time m .y) := by
  have h : (base m).timed (time m .y) := by
    apply timed_both
    · exact Extraction.timed (square m).R (size m)
    exact Matching.empty_time _
  exact h.add (fold_time m) (available m)

noncomputable def squareEdges (m : ℕ) : (x : Kind) → Matching (Pin (x.prepare m).Event)
  | .basis _ => Extraction.scanEdges (square m).R (size m)
  | .y => folded m

theorem square_time (m : ℕ) (b : Kind) : (squareEdges m b).timed (time m b) := by
  cases b
  · exact Extraction.timed (square m).R (size m)
  exact folded_time _

theorem available_out (b : Kind) (q : SurfaceQubit m) :
    (squareEdges m b).sink (finish m b q) := by
  apply (square_time m b).last
  intro x
  change (Calendar.kindTime m b x.1).val < (Calendar.kindTime m b (finish m b q).1).val + 1
  rw [PatchWire.finish_time]
  exact (Calendar.kindTime m b x.1).isLt

theorem applied (q : SurfaceQubit m) : (folded m).edge (close m q) (finish m .y q) :=
  Or.inr ⟨q, rfl, rfl⟩

end Preparation

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
