/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSpaceTerminal

/-!
# Exposed Bell inputs and readout pins

The first position on each of the three paths is available.
Only the output path reaches the final feedback gate.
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

namespace Terminal

open Bell (Pulse)
open Bell.Native (owner)

variable {Q : Type}

def prep (p : Bool) : Pulse := if p then .plus else .zero

theorem prep_stage : ∀ p, stage (prep p) = .load := by decide

theorem prep_injective : Function.Injective prep := by
  rintro (_|_) (_|_) h <;> simp_all [prep]

theorem prep_ne : ∀ p, prep p ≠ .waitInput := by decide

theorem data (q : Q) : (edges Q).source ((q, .waitInput), false) :=
  Part.source piece (apart Q) (i := (q, .data)) (a := (0 : Fin 4)) (chain.first 3)

theorem supply (q : Q) (p : Bool) : (edges Q).source ((q, prep p), false) := by
  cases p
  · exact Part.source piece (apart Q) (i := (q, .output)) (a := (0 : Fin 5)) (chain.first 4)
  exact Part.source piece (apart Q) (i := (q, .plus)) (a := (0 : Fin 4)) (chain.first 3)

theorem feedback (q : Q) : (edges Q).sink ((q, .feedback), false) :=
  Part.sink piece (apart Q) (i := (q, .output)) (a := (4 : Fin 5)) (chain.last 4)

theorem readX (q : Q) : (edges Q).sink ((q, .readX), false) :=
  Part.sink piece (apart Q) (i := (q, .data)) (a := (3 : Fin 4)) (chain.last 3)

theorem readZ (q : Q) : (edges Q).sink ((q, .readZ), false) :=
  Part.sink piece (apart Q) (i := (q, .plus)) (a := (3 : Fin 4)) (chain.last 3)

theorem route (q : Q) (w : Role) (i : Fin (length w)) :
    (edges Q).edge (onWire q w i.castSucc) (onWire q w i.succ) :=
  Part.link piece (apart Q) (i := (q, w)) (a := i.castSucc) (b := i.succ) (chain.step i)

end Terminal

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
