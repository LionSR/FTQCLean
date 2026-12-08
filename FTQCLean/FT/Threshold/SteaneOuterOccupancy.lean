/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterLocations

/-! # Coverage of the resident wires in the fixed factory

Pin multiplicities certify that no simultaneous operations share a wire
and that every surviving wire has either a gate or an idle. Each of the
fourteen lower factories occupies its own copy of the lower pins. The nine
subsequent encoder ticks have two disjoint copies of the same row layout.
The last two clocks each occupy both surviving 49-wire banks. -/

open Finset Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

def lowerLive (b : Bool) (k : Nat) : Finset Layout.Pin := univ.filter fun w =>
  w.1 = .candidate b ∨ (w.1 = .verifier b ∧ k < 19)

set_option maxRecDepth 100000 in
theorem lower_partition (j : Wire) : ∀ (b : Bool) (k : Fin 20),
    (∑ s : Preparation.Site, if clock (.lower b j s) = k.val
      then (Preparation.pins (b,s)).val else 0) = (lowerLive b k.val).val := by
  change ∀ (b : Bool) (k : Fin 20), (∑ s : Preparation.Site, if clock (.lower b 0 s) = k.val
    then (Preparation.pins (b,s)).val else 0) = (lowerLive b k.val).val
  decide +kernel

def encoderPins : OuterSite → Finset (Wire × Wire)
  | .inl (k,i) => {((outerPair k).1,i),((outerPair k).2,i)}
  | .inr ⟨_,j,i⟩ => {(j.val,i)}

theorem slot_pin (b : Bool) (k : Fin 9) (j i : Wire) :
    (j,i) ∈ encoderPins (slot k j i) ∧ clock (.encoder b (slot k j i)) = 20+k.val := by
  unfold slot
  split
  · simp [encoderPins,clock]
  · rename_i active
    push Not at active
    by_cases c : j = (outerPair k).1
    · simp [encoderPins,clock,c]
    · simp [encoderPins,clock,active c]

set_option maxRecDepth 100000 in
theorem encoder_partition (b : Bool) : ∀ k : Fin 9,
    (∑ s : OuterSite, if clock (.encoder b s) = 20+k.val then (encoderPins s).val else 0) =
      (univ : Finset (Wire × Wire)).val := by
  change ∀ k : Fin 9, (∑ s : OuterSite, if clock (.encoder false s) = 20+k.val
    then (encoderPins s).val else 0) = (univ : Finset (Wire × Wire)).val
  decide +kernel

def checkPins (w : Wire × Wire) : Finset (Bool × (Wire × Wire)) := {(false,w),(true,w)}

theorem check_partition : (∑ w, (checkPins w).val) =
    (univ : Finset (Bool × (Wire × Wire))).val := by decide +kernel

theorem terminal_partition : (∑ w : Bool × (Wire × Wire), ({w} : Finset _).val) =
    (univ : Finset (Bool × (Wire × Wire))).val := by decide +kernel

end Steane713.Ancilla.Preparation.Outer
