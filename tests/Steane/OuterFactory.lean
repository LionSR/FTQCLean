/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Containment
import FTQCLean.FT.Threshold.Steane.OuterCode.Law
/-! # Nonzero records and their original fault locations in the two-level factory -/

open Finset Matrix Steane713.Ancilla Steane713.Ancilla.Preparation
open Steane713.Ancilla.Preparation.Nested Steane713.Ancilla.Preparation.Outer
open Steane713.Syndrome

namespace OuterFactoryRegression

private def quiet : Outer.History := ⟨fun _ _ => Nested.clean,fun _ _ _ _ => 1,
  fun _ _ _ => 1,fun _ _ _ => 1⟩

private def encoderPulse : Outer.History := { quiet with encoder := fun b k j i =>
  if b = false ∧ k = 0 ∧ (j = 6 ∨ j = 4) ∧ i = 3 then Pauli.X () else 1 }

private def first : Outer.Address := .encoder false (.inl (0,3))

private theorem clean_path : Nested.clean.path = ∅ := by decide +kernel

theorem one_physical_pair : Outer.Confined encoderPulse {first} := by
  constructor
  · intro b j s
    change s ∈ Nested.clean.path → _
    simp [clean_path]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def spread (j : Wire) : Pauli Wire := if j ∈ ({0,2,4,6} : Finset Wire) then Pauli.X 3 else 1

/-- Both outputs of the first physical outer-encoder CNOT change. The
resulting X pattern reaches four blocks in each bank. The outer record is
accepted, and the final physical H turns the candidate errors into Zs. -/
theorem encoder_fanout (j : Wire) :
    outputFrame encoderPulse .bit j = spread j ∧ detectorFrame encoderPulse j = spread j ∧
    outputFrame encoderPulse .phase j =
      (if j ∈ ({0,2,4,6} : Finset Wire) then Pauli.Z 3 else 1) := by
  fin_cases j <;> decide +kernel

private def record : Words := fun j => (spread j).x

theorem changed_record : applyFrames (detectorFrame encoderPulse) Outer.zero record ≠ 0 ∧
    Outer.zero record = 0 ∧ accepts (decoded record) = true := by
  have eq : record = fun j => (detectorFrame encoderPulse j).x := by
    funext j
    rw [(encoder_fanout j).2.1]
    rfl
  refine ⟨eq ▸ shifted_record _,?_,by decide +kernel⟩
  classical
  rw [zero_entry,ite_eq_right]
  intro valid
  have h := LinearCode.mem_ofCheck.mp (valid.1 0)
  exact (by decide +kernel : Hamming743.checkMatrix *ᵥ record 0 ≠ 0) h

private theorem clean_weight : FactoryHistory.weight 0 0 ≠ 0 := by
  rw [FactoryHistory.weight_ne_zero,FactoryHistory.clean_frames.2]
  simp

theorem changed_branch_weight : reportWeight encoderPulse (0,0) *
    applyFrames (detectorFrame encoderPulse) Outer.zero record ≠ 0 := by
  have low : Nested.amplitude (fun _ => clean) 0 ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => clean_weight
  exact mul_ne_zero (mul_ne_zero low low) changed_record.1

/-- The first two physical verification CNOTs on one inner block both hit
both outputs. Their decoded verifier bit is wrong and the batch rejects. -/
private def twoCheck : Outer.History := { quiet with check := fun _ j i =>
    if j = 0 ∧ (i = 0 ∨ i = 1) then (Pauli.X ()) else 1 }

theorem two_locations : Outer.Confined twoCheck {Outer.Address.check 0 0,.check 0 1} := by
  constructor
  · intro b j s
    change s ∈ Nested.clean.path → _
    simp [clean_path]
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem two_checks_reject : (historyFlags twoCheck).check = false ∧
    applyFrames (detectorFrame twoCheck) Outer.zero (fun j => (detectorFrame twoCheck j).x) ≠ 0 ∧
    (outputFrame twoCheck .bit 0).support = {0,1} := by
  exact ⟨by decide +kernel,shifted_record _,by decide +kernel⟩

private def broken : Preparation.Seed where
  history := { value := fun t b => if t = .check 2 ∧ b = true then (Pi.single 2 1,0) else 0 }
  finish := 1

private def rejected : Outer.History := { quiet with lower := fun b j =>
  if b = true ∧ j = 0 then broken else Nested.clean }

theorem one_lower_address : Outer.Confined rejected
    {.lower true 0 (.inl (.check (.gate 2)))} := by
  constructor
  · intro b j s hs
    by_cases atFault : b = true ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := atFault
      have path : broken.path = {.inl (.check (.gate 2))} := by decide +kernel
      change s ∈ broken.path at hs
      rw [path,mem_singleton] at hs
      simp [hs]
    · simp [rejected,atFault,clean_path] at hs
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem lower_rejects : broken.path.card = 1 ∧
    historyFlags rejected = ⟨true,false,true⟩ := by decide +kernel

theorem rejection_mass : (∑ s : LowerRecords, ∑ m, Complex.normSq
    (reportWeight rejected s * applyFrames (detectorFrame rejected) Outer.zero m) *
      (if (flags (select s) m).ok then (0 : ℝ) else 1)) = 1 := by
  have law := flag_payoff rejected (fun f => if f.ok then (0 : ℝ) else 1)
  simpa only [lower_rejects.2,Flags.ok,Bool.and_false,Bool.false_and,
    Bool.false_eq_true,ite_false] using law

end OuterFactoryRegression
