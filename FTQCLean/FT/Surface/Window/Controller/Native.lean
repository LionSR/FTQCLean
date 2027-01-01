/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Physical
import FTQCLean.FT.Surface.Timed.Clock.Supplied
import FTQCLean.FT.Surface.Window.Register.Control

/-!
# Native drives of buffered jobs

One certificate records both the location assignment and duration.
Its three cases use exactly the sliding physical patch, fused data
input and folded Y circuits. The suffix of a window with fewer rows
is clipped at the end of the scan.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Initialization (Block)
open Timed (lastMark rounds rounds_eq scan)
open Timed.Calendar (Wired)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {m : ℕ}

theorem raw_patch (G : Initialization.Patch P X Z) (b : Bool) (d : ℕ)
    (f : Initialization.Pulse P X Z) (t : Initialization.Tape P X Z) :
    G.vector b d f t = pa (lastMark f) *ᵥ (pa (G.decision b d t) *ᵥ
      (rounds G.R f t *ᵥ Initialization.Patch.product b P)) := by
  rw [rounds_eq, Initialization.Patch.vector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

theorem raw_bit (f : Basis.Fault m) (b : F2) (t : Basis.Word m) :
    prepare f b t =
    pa (lastMark f) *ᵥ (pa (Basis.kick m b + (square m).decision false (m + 1) t) *ᵥ
      (rounds (square m).R f t *ᵥ Initialization.Patch.product false _)) := by
  rw [rounds_eq]
  rfl

inductive Installed : {P E : Type} → [Fintype P] → [DecidableEq P] →
    ℕ → ℕ → (E → Stamp) → Draw (Block P) → Prop
  | basic {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool) (d : ℕ)
      (f : Initialization.Pulse P X Z) (l : G.Location → Stamp)
      (wired : Wired G f l) (stream : G.Streaming b d) :
      Installed d (scan (Fintype.card P)) l (G.buffered b d f)
  | data {m : ℕ} (f : Basis.Fault m) (b : F2) (l : (square m).Location → Stamp)
      (wired : Wired (square m) f l) (stream : (square m).Streaming false (m + 1)) :
      Installed (m + 1) (scan (Fintype.card (SurfaceQubit m))) l (draw f b)
  | folded {m : ℕ} (f : Basis.Fault m) (l : Fold.Event m → Stamp)
      (wired : Wired (square m) f (l ∘ Sum.inl))
      (stream : (square m).Streaming true (m + 1)) :
      Installed (m + 1) (scan (Fintype.card (SurfaceQubit m)) + 1) l
        (((square m).buffered true (m + 1) f).map (Fold.finish (l ∘ Sum.inr)))

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
