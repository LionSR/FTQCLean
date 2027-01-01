/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.RecordedHistory

/-! # Feeding the two normalized candidate frames into the extraction circuit -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction
open GateTeleportation (tensorBlock)

namespace Steane713.Ancilla.FactoryHistory

def tilt : Axis → Pauli Wire → Pauli Wire
  | .bit, P => PauliAut.transversalH Wire P
  | .phase, P => P

theorem basis_act (a : Axis) (P : Pauli Wire) (u : Ket) :
    basis a (act P u) = act (tilt a P) (basis a u) := by
  cases a with
  | phase => rfl
  | bit =>
    change H *ᵥ (Pauli.toMatrix P *ᵥ u) = Pauli.toMatrix _ *ᵥ (H *ᵥ u)
    rw [mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← mulVec_mulVec]
    rfl

def atConversion (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (selected b : Bool) :=
  f.operator .convert b * (if b = selected then tilt a (C b) else C b)

/-- An algebraic encoding of both incident factory frames for the recorded
branch. Its converted labels have no role in identifying physical faults. -/
def compiled (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (selected : Bool) : Labels where
  value t b := if t = .convert then
    ((atConversion f C a selected b).x,(atConversion f C a selected b).z) else f.value t b
  phase t b := if t = .convert then Pi.single 0 (atConversion f C a selected b).phase
    else f.phase t b

theorem conversion (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (v b : Bool) :
    (compiled f C a v).operator .convert b = atConversion f C a v b := by
  ext <;> simp [compiled, Labels.operator, signed, pauli, xz]

theorem other_pin (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (v b : Bool) {t : Extraction.Pin}
    (ht : t ≠ .convert) : (compiled f C a v).operator t b = f.operator t b := by
  simp [compiled, Labels.operator, ht]

theorem input_frames (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (b : Bool) :
    let g := compiled f C a b
    pre g b = pre f b * tilt a (C b) ∧ post g b = post f b ∧
      spareWord g b = spareWord f b * C (!b) := by
  dsimp only
  cases b <;> simp [pre, post, spareWord, conversion, other_pin _ _ _ _ _ (by decide :
    Extraction.Pin.disabled ≠ .convert), other_pin _ _ _ _ _ (by decide :
    Extraction.Pin.spare ≠ .convert), other_pin _ _ _ _ _ (by decide :
    Extraction.Pin.readout ≠ .convert), atConversion, mul_assoc]

theorem coupled_input (f : Labels) (C : Bool → Pauli Wire) (a : Axis) (b : Bool) (x y : Ket) :
    coupled f a b (tensorBlock x (basis a (act (C b) y))) =
      coupled (compiled f C a b) a b (tensorBlock x (basis a y)) := by
  obtain ⟨before,after,_⟩ := input_frames f C a b
  rw [basis_act, coupled, coupled, before, after, error_product, error_product, ← act_mul]
  rfl

def detectorLabel (h : History) : Label := ((verifierFrame h).x,(verifierFrame h).z)

theorem detector_word (h : History) : pauli (detectorLabel h) = verifierFrame h := by
  ext <;> simp [detectorLabel, pauli, xz, verifierFrame, part]

theorem native_candidate (h : History) (m : Word) :
    output h m = act (candidate h) (detectorFactory (detectorLabel h) m) := by
  rw [output_eq, detectorFactory_eq, weight_eq]
  simp only [verifier, detector_word, act, mulVec_smul]

/-- A stabilizer-equivalent representative is valid only after proving its
action on the *known* candidate ket, including the relative phase. -/
theorem candidate_representative (h : History) (C : Pauli Wire)
    (eq : act C zeroKet = act (candidate h) zeroKet) (m : Word) :
    output h m = act C (detectorFactory (detectorLabel h) m) := by
  rw [native_candidate, detectorFactory_eq]
  simp only [act, mulVec_smul] at eq ⊢
  rw [eq]

end Steane713.Ancilla.FactoryHistory
