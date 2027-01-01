/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.ScanEnds
import FTQCLean.FT.Surface.Routing.Operations.Both

/-!
# The three paths of a physical Bell terminal

Data and plus stop at distinct destructive measurements. The
zero wire continues through the feedback or terminal detector.
The native owner table checks both pins of the shared CNOTs.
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

abbrev Role := Bell.Native.Wire

def length : Role → ℕ
  | .data | .plus => 3
  | .output => 4

def address : (w : Role) → Fin (length w + 1) → Pin Pulse
  | .data => ![(.waitInput, false), (.waitFirst, false), (.consume, false), (.readX, false)]
  | .plus => ![(.plus, false), (.create, false), (.consume, true), (.readZ, false)]
  | .output => ![(.zero, false), (.create, true), (.waitNext, false), (.waitOutput, false),
      (.feedback, false)]

theorem physical (w : Role) : ∀ i, owner (stage (address w i).1) w = some (address w i) := by
  cases w <;> decide

theorem step (w : Role) : ∀ i, (Offset.offset (stage (address w i).1)).val = i.val := by
  cases w <;> decide

theorem covered : ∀ (p : Pulse) (b : Bool), (b = false ∨ p = .create ∨ p = .consume) →
    ∃ w i, address w i = (p, b) := by decide

theorem unique {w v : Role} {i : Fin (length w + 1)} {j : Fin (length v + 1)}
    (e : address w i = address v j) : w = v := by
  have h := physical w i
  rw [e] at h
  exact (Bell.Native.unique h (physical v j)).2

def onWire (q : Q) (w : Role) : Fin (length w + 1) ↪ Pin (Q × Pulse) where
  toFun i := ((q, (address w i).1), (address w i).2)
  inj' := by
    intro i j h
    have eq : (address w i).1 = (address w j).1 := (Prod.mk.inj (Prod.mk.inj h).1).2
    exact Fin.ext ((step w i).symm.trans
      ((congrArg (fun p => (Offset.offset (stage p)).val) eq).trans (step w j)))

def piece (x : Q × Role) := track (onWire x.1 x.2)

theorem apart (Q : Type) : Part.separate (piece (Q := Q)) := by
  rintro ⟨q, w⟩ ⟨v, z⟩ i j h
  have e := Prod.mk.inj h
  exact Prod.ext (Prod.mk.inj e.1).1
    (unique (w := w) (v := z) (i := i) (j := j) (Prod.ext (Prod.mk.inj e.1).2 e.2))

def edges (Q : Type) := Part.parallel piece (apart Q)

def time (T : ℕ) (a : Pin (Q × Pulse)) := (Offset.atPulse T a.1.2).val

theorem timed (Q : Type) (T : ℕ) : (edges Q).timed (time T) := by
  apply Part.timed
  rintro ⟨q, w⟩
  exact chain.timed (length w) (scan T) fun i => congrArg (scan T + ·) (step w i)

end Terminal

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
