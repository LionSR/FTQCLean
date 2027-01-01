/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.ScanCover
import FTQCLean.FT.Surface.Routing.Operations.RowEnds
import FTQCLean.FT.Surface.Routing.Operations.Strip

/-!
# Occupancy of pair and rectangular operations

All gates of either alternative have a reservation. The data
handoff itself uses only the selected alternative. For the two
Bell CNOTs both live operands share the same occurrence.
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

open Bell (Pulse)
open Memory.Extraction (Round pairRound)

namespace Terminal

variable {Q : Type}

theorem live (q : Q) (w : Role) (i : Fin (length w + 1)) :
    (edges Q).live (onWire q w i) :=
  Part.live piece (apart Q) (i := (q, w)) (a := i)
    (chain.live (d := length w) (by cases w <;> decide) i)

theorem present (q : Q) (p : Pulse) (b : Bool) (h : b = false ∨ p = .create ∨ p = .consume) :
    (edges Q).live ((q, p), b) := by
  obtain ⟨w, i, e⟩ := covered p b h
  have l := live q w i
  change (edges Q).live ((q, (address w i).1), (address w i).2) at l
  rw [e] at l
  exact l

theorem cover (q : Q) (p : Pulse) : (edges Q).live ((q, p), false) :=
  present q p false (Or.inl rfl)

end Terminal

theorem Row.cover (s : Bool) (x : Local K) : (Row.edges K s).live (x, false) := by
  refine Matching.live.add ?_ (Row.available K s)
  rcases x with a|a|⟨q, p⟩
  · exact left_live _ (Extraction.cover (pairRound (K + 1)) a)
  · exact right_live _ (left_live _ (Extraction.cover (Merged.checks (K + 1)) a))
  exact right_live _ (right_live _ (Terminal.cover q p))

theorem Strip.cover {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X) {T : ℕ}
    (x : Occurrence R P T) : (Strip.edges R T).live (x, false) := by
  refine Matching.live.add ?_ (Strip.available R T)
  rcases x with a|⟨q, p⟩
  · exact left_live _ (Extraction.cover R a)
  exact right_live _ (Terminal.cover q p)

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
