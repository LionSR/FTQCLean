/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Concatenated
/-! # Signed preparation, honest exhaustion and a propagated inner fault -/

open Finset Steane713.Ancilla Steane713.Ancilla.FactoryHistory Steane713.Ancilla.Preparation
open Steane713.Syndrome
open Steane713.Syndrome.HadamardRect (syndromeOf)

namespace DecodedPrepRegression

private def unitWord (j : Wire) : Word := Pi.single j 1

/-- Both output pins of the last physical candidate-encoder CNOT receive Z. -/
private def jointFault : Seed where
  history := { value := fun t b =>
    if t = .encoder 8 ∧ b = false then (0,unitWord 3 + unitWord 0) else 0 }
  finish := 1

private def reject : Seed where
  history := { value := fun t b => if t = .check 2 ∧ b = true then (unitWord 2,0) else 0 }
  finish := 1

theorem accepted_encoder_fault :
    jointFault.path = {Sum.inl (.encode false (.cnotOrWait 8 2))} ∧
    frame .bit jointFault = Pauli.Z 4 ∧ frame .phase jointFault = Pauli.X 4 ∧
    syndromeOf (frame .bit jointFault) ≠ 0 ∧
    label .bit jointFault = 1 ∧ label .phase jointFault = 1 := by decide +kernel

private def backup : Attempts := fun b => if b then Nested.clean else reject

theorem first_backup : port backup = some true ∧
    result .bit backup = some 0 ∧ result .phase backup = some 0 := by decide +kernel

theorem both_rejected : reject.path.card = 1 ∧
    port (fun _ => reject) = none ∧ amp (fun _ => reject) (unitWord 2,unitWord 2) ≠ 0 := by
  refine ⟨by decide +kernel,by decide +kernel,mul_ne_zero ?_ ?_⟩ <;>
    apply (weight_ne_zero _ _).mpr <;>
    rw [show (verifierFrame reject.history).x = unitWord 2 from by decide +kernel,sub_self] <;>
    exact S.zero_mem

/-- Two different final locations suffice for a silent eigenvalue flip. -/
private def latePair (a : Axis) : Seed := ⟨0,fun j => if j = 0 ∨ j = 1
  then (match a with | .bit => Pauli.X () | .phase => Pauli.Z ()) else 1⟩

theorem silent_pair (a : Axis) : (latePair a).path.card = 2 ∧
    result a (fun b => if b then Nested.clean else latePair a) = some 1 := by
  cases a <;> decide +kernel

private def batch : Nested.Batch := fun j => if j = 6 then jointFault else Nested.clean

/-- The nontrivial signed frame reaches four different blocks on the same
inner wire. All four residuals are removed by the fixed single-error recovery. -/
theorem fanout (j : Wire) : Nested.transported (Nested.inputFrames batch) j =
    if j ∈ ({6,4,2,0} : Finset Wire) then Pauli.X 4 else 1 := by
  fin_cases j <;> decide +kernel

end DecodedPrepRegression
