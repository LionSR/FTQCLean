/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Dual
import FTQCLean.FT.Surface.Trellis.Controller.Bit
import FTQCLean.FT.Surface.Window.Controller.Offsets

/-!
# A fixed pair of readers for each preparation

The report callback is the physical assignment to the actual
readout locations. Only the current layer is visible in a transition.
The input or folding pulse uses the output of the two readers.
The fault arguments specify the noisy Kraus matrices, with no
fault argument supplied to a reader.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Initialization (Block)
open Initialization.Patch (Sensor emitted)
open Buffered.Feedback (aFold pair vector)

variable {P X Z E Ω : Type} [Fintype P] [DecidableEq P]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {m : ℕ}

structure Driver (E : Type) (D : Ω → Draw (Block P)) where
  controller : Trellis.Reader P E
  report : ∀ ω, (D ω).Tape → E → F2
  finish : ∀ ω, (D ω).Tape → Bell.Mask P → ℝ × Block P

variable (G : Initialization.Patch P X Z)

noncomputable def reader (b : Bool) (f : Sensor P X Z ↪ E) :=
  Trellis.pair G.x G.z b (fun i z => f (.inl (i, z))) (fun i x => f (.inr (i, x)))

omit [DecidableEq X] [DecidableEq Z] in
theorem reads (b : Bool) (f : Sensor P X Z ↪ E) (t : E → ℕ)
    (a : ∀ i c, t (f (.inl (i, c))) = i.val * 21 + 10)
    (c : ∀ i x, t (f (.inr (i, x))) = i.val * 21 + 20)
    (w : Initialization.Tape P X Z) :
    (reader G b f).output t (emitted f w) = G.online b w := by
  have z : (fun i => emitted f w ∘ (fun y => f (.inl (i, y)))) = fun i => (w i).1 :=
    funext fun i => funext (Initialization.Patch.at_z f w i)
  have x : (fun i => emitted f w ∘ (fun y => f (.inr (i, y)))) = fun i => (w i).2 :=
    funext fun i => funext (Initialization.Patch.at_x f w i)
  rw [reader, Trellis.both _ _ _ _ _ t _ a c, z, x]
  rfl

noncomputable def basic (b : Bool) (f : Ω → Initialization.Pulse P X Z) :
    Driver G.Location (fun ω => G.onlineDraw b (f ω)) where
  controller := reader G b G.sensors
  report _ := emitted G.sensors
  finish ω w v := Buffered.Feedback.pair (vector G b (f ω) w v)

noncomputable def initial (b : F2) (f : Ω → Basis.Fault m) :
    Driver (square m).Location (fun ω => draw (f ω) b) where
  controller := reader (square m) false (square m).sensors
  report _ := emitted (square m).sensors
  finish ω w v := Buffered.Feedback.pair (vector (square m) false (f ω) w (Basis.kick m b + v))

noncomputable def folded (f : Ω → Basis.Fault m) (l : Ω → Fold.Event m → Stamp) :
    Driver (Fold.Event m) (fun ω =>
      ((square m).onlineDraw true (f ω)).map (Fold.finish (l ω ∘ Sum.inr))) where
  controller := reader (square m) true (aFold m)
  report _ := emitted (aFold m)
  finish ω w v :=
    let z := vector (square m) true (f ω) w v
    (mass z, Fold.finish (l ω ∘ Sum.inr) (Block.pack z))

variable {D : Ω → Draw (Block P)}

noncomputable def Driver.deliver (C : Driver E D) (t : E → ℕ) (ω : Ω) (w : (D ω).Tape) :=
  C.finish ω w (C.controller.output t (C.report ω w))

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
