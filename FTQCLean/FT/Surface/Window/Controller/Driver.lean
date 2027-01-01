/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Bit
import FTQCLean.FT.Surface.Timed.Pairs.Native
import FTQCLean.FT.Surface.Window.Preparation.Sensors

/-!
# Connecting the finite register to the three physical preparations

A driver pairs the classical transitions with the final physical
pulse on a Kraus branch. The output norm supplies its weight.
For folded Y the extra pulse then acts on the packed block.
One encoding and one transition work for all physical seeds.
The report map passes through the layer gate before every update.
The use of the raw tape by `vector` is the chronological product
of the native operations. The feedback mask is read from the bank.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Initialization.Patch (Slots emitted)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z)

structure Driver (E : Type) (d : ℕ) (D : Ω → Draw (Block P)) where
  port : Initialization.Patch.Port P E d
  report : ∀ ω, (D ω).Tape → E → F2
  trials : ∀ ω, (D ω).Tape → ℕ
  output : ∀ ω, (D ω).Tape → (P → Slots d) → ℝ × Block P

def Driver.program {E : Type} {d : ℕ} {D : Ω → Draw (Block P)}
    (C : Driver E d D) (t : E → ℕ) (ω : Ω) (w : (D ω).Tape) :=
  C.port.connect t (C.report ω w)

noncomputable def aFold (m : ℕ) :=
  (square m).sensors.trans (Layout.left _ (Fold.Site m))

noncomputable def attempts (b : Bool) (d : ℕ) (w : Initialization.Tape P X Z) :=
  G.x.work (!b) d (fun i => (w i).1) (Fintype.card P + 1) +
    G.z.work b d (fun i => (w i).2) (Fintype.card P + 1)

noncomputable def pair (v : (P → F2) → ℂ) := (mass v, Block.pack v)

noncomputable def vector (b : Bool) (f : Initialization.Pulse P X Z)
    (w : Initialization.Tape P X Z) (a : Bell.Mask P) :=
  pa (Timed.lastMark f) *ᵥ (pa a *ᵥ
    (Timed.rounds G.R f w *ᵥ Initialization.Patch.product b P))

noncomputable def basic (b : Bool) (d : ℕ) (e : G.Registers b d ↪ (P → Slots d))
    (f : Ω → Initialization.Pulse P X Z) :
    Driver G.Location d (fun ω => G.buffered b d (f ω)) where
  port := G.panel b d e G.sensors
  report _ := emitted G.sensors
  trials _ := attempts G b d
  output ω w a := pair (vector G b (f ω) w (G.answer b d e a))

noncomputable def data (b : F2)
    (e : (square m).Registers false (m + 1) ↪ (SurfaceQubit m → Slots (m + 1)))
    (f : Ω → Basis.Fault m) :
    Driver (square m).Location (m + 1) (fun ω => draw (f ω) b) where
  port := (square m).panel false (m + 1) e (square m).sensors
  report _ := emitted (square m).sensors
  trials _ := attempts (square m) false (m + 1)
  output ω w a := pair (vector (square m) false (f ω) w
    (Basis.kick m b + (square m).answer false (m + 1) e a))

noncomputable def folded
    (e : (square m).Registers true (m + 1) ↪ (SurfaceQubit m → Slots (m + 1)))
    (f : Ω → Basis.Fault m) (l : Ω → Fold.Event m → Stamp) :
    Driver (Fold.Event m) (m + 1) (fun ω =>
      ((square m).buffered true (m + 1) (f ω)).map (Fold.finish (l ω ∘ Sum.inr))) where
  port := (square m).panel true (m + 1) e (aFold m)
  report _ := emitted (aFold m)
  trials _ := attempts (square m) true (m + 1)
  output ω w a :=
    let v := vector (square m) true (f ω) w ((square m).answer true (m + 1) e a)
    (mass v, Fold.finish (l ω ∘ Sum.inr) (Block.pack v))

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
