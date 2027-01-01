/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Rectangle
import FTQCLean.FT.Threshold.Steane.Syndrome.ThreeRoundTranscript

/-!
# A nonzero pair-fault transcript for the two-block CNOT

One physical CNOT at column zero suffers a simultaneous X on the control and
target outputs. Both trailing ECs observe the changed raw bit record in all
three rounds. Their frame updates restore the logical CNOT on every encoded input.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.CNOT

def repeated (r : Log) : Transcript := ⟨r, r, r⟩

def bothBanks (r : Log) : Boundary := ⟨repeated r, repeated r⟩

def flipLog : Log := { zeroLog with bit.raw := Pi.single 0 1 }

noncomputable def bothFlip := Universality.pauliX ⊗ₖ Universality.pauliX

/-- A concrete pair fault hits both data blocks before the ECs. -/
theorem both_flip_action (i : Wire) :
    column i bothFlip = errorOp (Pauli.X i) (Pauli.X i) := by
  apply product_ext
  intro x y
  rw [bothFlip, column_product, onWire_flip, error_product]

private theorem repeat_correct (r : Log) (x : Ket) (hx : x ∈ code.codeSpace) :
    (repeated r).branch .ideal (act (representative (sector r)) x) =
      scalar r ^ 3 • x := by
  have coord : sectorCoordinates (act (representative (sector r)) x) =
      Pi.single (sector r) ⟨x, hx⟩ := by
    apply sectorCoordinates.symm.injective
    change assemble (sectorCoordinates _) = assemble _
    rw [assemble_coordinates, assemble_single]
  rw [Transcript.ideal_sector]
  simp only [repeated, Transcript.amplitude, and_self, ite_true, coord, Pi.single_eq_same]
  exact congrArg (· • x) (by ring)

theorem zero_record_nonzero : scalar zeroLog ≠ 0 := by
  simp [Layout.ThreeRound.scalar, RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent,
    Event.coeff, Event.spectator, idealBranch_eq, zeroLog, Record.spare, amplitude, Log.selected,
    Record.used, zeroKet_apply, scale_ne_zero]

theorem repeat_zero (x : Ket) (hx : x ∈ code.codeSpace) :
    (repeated zeroLog).branch .ideal x = scalar zeroLog ^ 3 • x := by
  have h0 : representative (sector zeroLog) = 1 := by decide
  simpa only [h0, act, map_one, one_mulVec] using repeat_correct zeroLog x hx

theorem repeat_flip (x : Ket) (hx : x ∈ code.codeSpace) :
    (repeated flipLog).branch .ideal (act (Pauli.X 0) x) = scalar zeroLog ^ 3 • x := by
  have hX : representative (sector flipLog) = Pauli.X 0 := by decide
  simpa only [hX, show scalar flipLog = scalar zeroLog from rfl] using repeat_correct flipLog x hx

/-- The unnormalized branch amplitude of the four EC transcripts is the product
of twelve nonzero round amplitudes. Both raw bit reports change at the faulty gate. -/
theorem both_flip_transcript :
    sector flipLog ≠ sector zeroLog ∧ scalar zeroLog ^ 12 ≠ 0 ∧
    ∀ d ∈ Encoded,
      (Path.fault (.inr (.inl 0)) bothFlip).branch (bothBanks zeroLog) (bothBanks flipLog) d =
        scalar zeroLog ^ 12 • (U *ᵥ d) := by
  refine ⟨by decide, pow_ne_zero _ zero_record_nonzero, fun d hd => ?_⟩
  let k := scalar zeroLog ^ 3
  have pre := blocks_scalar_on_code ((repeated zeroLog).branch .ideal)
    ((repeated zeroLog).branch .ideal) LinearMap.id LinearMap.id LinearMap.id k k
    (fun _ _ => rfl) repeat_zero repeat_zero d hd
  have post := blocks_scalar_on_code ((repeated flipLog).branch .ideal)
    ((repeated flipLog).branch .ideal) (Pauli.toMatrix (Pauli.X 0)).mulVecLin
    (Pauli.toMatrix (Pauli.X 0)).mulVecLin (errorOp (Pauli.X 0) (Pauli.X 0)) k k
    (error_product _ _) repeat_flip repeat_flip (U *ᵥ d) (logical_encoded hd)
  change (bothBanks flipLog).ideal
    ((Gate.fault 0 bothFlip).matrix *ᵥ (bothBanks zeroLog).ideal d) = _
  change (bothBanks zeroLog).ideal d = _ at pre
  change (bothBanks flipLog).ideal _ = _ at post
  rw [pre, mulVec_smul, map_smul, Gate.fault_apply, both_flip_action, post,
    smul_smul]
  congr 1
  dsimp [k]
  ring

end Steane713.Syndrome.CNOT
