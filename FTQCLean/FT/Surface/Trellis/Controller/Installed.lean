/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Driver

/-!
# The three physical preparation drives

These are the only shapes of a driver installation. The same
controller and the same readout addresses work for every fault draw,
including draws on which the underlying packet is bad. The native
scan is followed by the noisy final pulse. Folded preparations also
use the entire charged phase layer.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Initialization (Block)
open Timed.Calendar (Wired)
open Buffered.Feedback (aFold Timing pair vector)

variable {Ω : Type}

inductive Linked : {P E : Type} → [Fintype P] → [DecidableEq P] →
    (E → ℕ) → (Ω → E → Stamp) → (D : Ω → Draw (Block P)) → Driver E D → Prop
  | plain {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool)
      (f : Ω → Initialization.Pulse P X Z) (t : G.Location → ℕ) (beats : Timing G t)
      (l : Ω → G.Location → Stamp) (wired : ∀ ω, Wired G (f ω) (l ω)) :
      Linked t l _ (basic G b f)
  | input {m : ℕ} (b : F2) (f : Ω → Basis.Fault m) (t : (square m).Location → ℕ)
      (beats : Timing (square m) t) (l : Ω → (square m).Location → Stamp)
      (wired : ∀ ω, Wired (square m) (f ω) (l ω)) :
      Linked t l _ (initial b f)
  | y {m : ℕ} (f : Ω → Basis.Fault m) (t : Fold.Event m → ℕ)
      (beats : Timing (square m) (t ∘ Sum.inl)) (l : Ω → Fold.Event m → Stamp)
      (wired : ∀ ω, Wired (square m) (f ω) (l ω ∘ Sum.inl)) :
      Linked t l _ (folded f l)

variable {P E : Type} [Fintype P] [DecidableEq P] {t : E → ℕ} {l : Ω → E → Stamp}
    {D : Ω → Draw (Block P)} {C : Driver E D}

theorem Linked.capacity (h : Linked t l D C) :
    Fintype.card C.controller.State ≤ 2 ^ Trellis.allot (Fintype.card P) := by
  cases h <;> exact Trellis.fits_pair _ _ _ _ _

theorem Linked.delivered (h : Linked t l D C) (ω : Ω) (w : (D ω).Tape) :
    C.deliver t ω w = ((D ω).weight w, (D ω).value w) := by
  cases h with
  | plain G b f t beats l _ =>
    have eq := reads G b G.sensors t beats.first beats.second w
    simp only [Driver.deliver, basic, eq, Buffered.Feedback.pair, vector,
      Initialization.Patch.onlineDraw,
      Initialization.Patch.onlineVector, Timed.rounds_eq, Matrix.mulVec_mulVec]
    rfl
  | @input m b f t beats l _ =>
    have eq := reads (square m) false (square m).sensors t beats.first beats.second w
    simp only [Driver.deliver, initial, eq, draw, Buffered.Feedback.pair, vector,
      prepare, Timed.rounds_eq]
    rfl
  | @y m f t beats l _ =>
    change Basis.Word m at w
    have eq := reads (square m) true (aFold m) t beats.first beats.second w
    simp only [Driver.deliver, folded, eq, Draw.map, vector,
      Initialization.Patch.onlineDraw,
      Initialization.Patch.onlineVector, Timed.rounds_eq, Matrix.mulVec_mulVec]
    rfl

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
