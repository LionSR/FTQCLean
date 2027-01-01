/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Jobs

/-!
# Native matrices for the actual supply tapes

The correction and its trailing fault are one physical pulse. Data
uses that same pulse for its bit-dependent logical string. Both
identities hold before normalizing or discarding any private tape.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

open Initialization (Block)
open Memory.Extraction (Stamp)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {m : ℕ}

theorem raw_patch (G : Initialization.Patch P X Z) (b : Bool)
    (f : Initialization.Pulse P X Z) (t : Initialization.Tape P X Z) :
    G.prepare b f t = pa (lastMark f) *ᵥ (pa (G.feed b t) *ᵥ
      (rounds G.R f t *ᵥ Initialization.Patch.product b P)) := by
  rw [rounds_eq, Initialization.Patch.prepare, Initialization.Patch.op,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

theorem raw_bit (f : Basis.Fault m) (b : F2) (t : Basis.Word m) :
    Basis.prepare f b t = pa (lastMark f) *ᵥ (pa (Basis.kick m b + (square m).feed false t) *ᵥ
      (rounds (square m).R f t *ᵥ Initialization.Patch.product false _)) := by
  rw [rounds_eq]
  rfl

def Wired (G : Initialization.Patch P X Z) (f : Initialization.Pulse P X Z)
    (l : G.Location → Stamp) :=
  ∀ e : G.Location, let z := G.table.place e; f z.1 z.2 = l e

inductive Drives : {P E : Type} → [Fintype P] → [DecidableEq P] →
    (E → Stamp) → Draw (Block P) → Prop
  | basic {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool)
      (f : Initialization.Pulse P X Z) (l : G.Location → Stamp)
      (wired : Wired G f l) : Drives l (G.sample b f)
  | data {m : ℕ} (f : Basis.Fault m) (b : F2) (l : (square m).Location → Stamp)
      (wired : Wired (square m) f l) : Drives l (Basis.draw f b)
  | folded {m : ℕ} (f : Basis.Fault m) (l : Fold.Event m → Stamp)
      (wired : Wired (square m) f (l ∘ Sum.inl)) :
      Drives l (((square m).sample true f).map (Fold.finish (l ∘ Sum.inr)))

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
