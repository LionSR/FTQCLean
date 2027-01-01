/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Driver
import FTQCLean.FT.Surface.Window.Controller.Native

/-!
# The correction address is independent of the physical seed

The three constructors specify an entire family at once. The
circuit, role, bit and classical encoding precede the seed. Only
the noise ledger and private reports vary. The returned state
and its original weight agree even on a zero-weight branch.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.Calendar (Wired)
open Initialization.Patch (Slots)
open Memory.Extraction (zBeat xBeat)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

section

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z)

structure Timing (t : G.Location → ℕ) : Prop where
  first : ∀ i c, t (.inl ⟨(i, zBeat Memory.Extraction.last), Sum.inl c⟩) = i.val * 21 + 10
  second : ∀ i c, t (.inl ⟨(i, xBeat Memory.Extraction.last), Sum.inl c⟩) = i.val * 21 + 20
  apply : ∀ q, t (.inr q) = (Fintype.card P + 1) * 21

end

inductive Linked : {P E : Type} → [Fintype P] → [DecidableEq P] →
    (d : ℕ) → (E → ℕ) → (Ω → E → Stamp) → (D : Ω → Draw (Block P)) → Driver E d D → Prop
  | plain {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool) (d : ℕ)
      (e : G.Registers b d ↪ (P → Slots d)) (f : Ω → Initialization.Pulse P X Z)
      (t : G.Location → ℕ) (beats : Timing G t)
      (l : Ω → G.Location → Stamp) (wired : ∀ ω, Wired G (f ω) (l ω)) :
      Linked d t l _ (basic G b d e f)
  | input {m : ℕ} (b : F2)
      (e : (square m).Registers false (m + 1) ↪ (SurfaceQubit m → Slots (m + 1)))
      (f : Ω → Basis.Fault m) (t : (square m).Location → ℕ) (beats : Timing (square m) t)
      (l : Ω → (square m).Location → Stamp)
      (wired : ∀ ω, Wired (square m) (f ω) (l ω)) :
      Linked (m + 1) t l _ (data b e f)
  | y {m : ℕ} (e : (square m).Registers true (m + 1) ↪ (SurfaceQubit m → Slots (m + 1)))
      (f : Ω → Basis.Fault m) (t : Fold.Event m → ℕ) (beats : Timing (square m) (t ∘ Sum.inl))
      (l : Ω → Fold.Event m → Stamp)
      (wired : ∀ ω, Wired (square m) (f ω) (l ω ∘ Sum.inl)) :
      Linked (m + 1) t l _ (folded e f l)

theorem Linked.correct {P E : Type} [Fintype P] [DecidableEq P]
    {d : ℕ} {t : E → ℕ} {l : Ω → E → Stamp} {D : Ω → Draw (Block P)} {C : Driver E d D}
    (h : Linked d t l D C) (ω : Ω) (w : (D ω).Tape) :
    C.output ω w ((C.program t ω w).run ((Fintype.card P + 1) * 21)) =
      ((D ω).weight w, (D ω).value w) := by
  cases h with
  | plain G b d e f t beats l _ =>
    have h := G.connected b d e G.sensors t beats.first beats.second w
    simp only [basic, Driver.program, h, pair, Initialization.Patch.buffered, vector]
    rw [G.corrected b d e w, raw_patch G b d (f ω) w]
  | @input m b e f t beats l _ =>
    have h := (square m).connected false (m + 1) e (square m).sensors t
      beats.first beats.second w
    simp only [data, Driver.program, h, draw, pair, vector]
    rw [(square m).corrected false (m + 1) e w, raw_bit (f ω) b w]
  | @y m e f t beats l _ =>
    change Basis.Word m at w
    have h := (square m).connected true (m + 1) e (aFold m) t beats.first beats.second w
    simp only [folded, Driver.program, h, Draw.map, Initialization.Patch.buffered, vector]
    rw [(square m).corrected true (m + 1) e w, ← raw_patch (square m) true (m + 1) (f ω) w]
    rfl

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
