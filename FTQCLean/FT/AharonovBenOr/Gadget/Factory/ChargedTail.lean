/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.DitTail

/-!
# One fault budget through the final corrections

Correction of incoming Weyl errors and of one replaced SUM gate with a single count of the faults.
-/

open Matrix Finset

/-!
## One occurrence across a replaced SUM and the appended dit circuit

Both mutually exclusive cases evaluate the same scheduled prefix,
phase half, and appended history. One allocated occurrence cannot be
spent on the earlier SUM and again on the appended circuit.
-/

namespace FTQCLean.AharonovBenOr.FactoryChargedDitTail

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultSets RecoveryFaultLocations RecoveryResourceBoundary
open CompiledRecoveryAttachment FactoryActiveExtraction FactoryCompiledDitTail
open FactoryNoisyCompiledDitTail AddressedFaultSupport QuantumCircuit
open RepeatedExtraction (addressedExtraction)
open FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- This choice records an actual earlier cut rather than a number of
disturbed data sites. Every marked replacement costs one even if its
matrix happens to agree with the ideal SUM. -/
inductive EarlierDitBranch (sX : Schedule I) (p : ℕ) [Fact p.Prime] where
  | clean
  | replaced (f : Cut I) (hs : f.visits = sX.visits)
      (F : Matrix (Input I p) (Input I p) ℂ)
      (hF : F ∈ ManyBody.supportedOperators
        (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)

def EarlierDitBranch.charge {sX : Schedule I} : EarlierDitBranch sX p → ℕ
  | .clean => 0
  | .replaced _ _ _ _ => 1

/-- The selected prefix uses the named scheduled circuit in the clean
case and replaces precisely the named two-port SUM in the other case. -/
noncomputable def EarlierDitBranch.run {sX : Schedule I} (E : EarlierDitBranch sX p)
    (C : LinearCode Dit I) (qX : ℕ) (bX : W) : Joint →ₗ[ℂ] (R × Out → ℂ) :=
  match E with
  | .clean => ditRun p sX C qX bX
  | .replaced f _ F _ => replacedDitRun sX C qX bX f F

/-- A zero charge reinstates the same compiled half, on any input.
This equality is at the physical output, not just after a code decoder. -/
theorem historyDit_eq_ditRun_of_charge_zero {s : Schedule I} {C : LinearCode Dit I}
    {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W)
    (h : appendCharge H T = 0) :
    (historyDit (R := R) H T b) = ditRun p s C q b := by
  obtain ⟨hH, hT⟩ := appendCharge_zero_evaluations H T h
  apply LinearMap.ext
  intro v
  change runHalfInput C b (evalHistory H.steps) (evalHistory T.steps) v = _
  rw [hH, hT]
  calc
    _ = loadedHalf s C q b 1 1 (uniformBank C) v := by rw [loadedHalf_uniform, mul_one, mul_one]
    _ = _ := loadedHalf_clean s C q b v

end FTQCLean.AharonovBenOr.FactoryChargedDitTail

/-!
## Shared occurrence correction for coherent incoming Weyl errors

The same actual clean/faulty histories used for dit shifts can also
correct an incoming phase word. The phase margin counts the union of
its support with the wire of an earlier active SUM replacement. No
phase margin is charged for a later fault in the appended dit circuit.
-/

section

open scoped Matrix

namespace FTQCLean.AharonovBenOr.FactoryChargedWeylTail

open JointExtractionFault JointPhaseExtractionFault
open FactoryTerminalWeylBudget (bankKet)
open RecoveryLaneFault RecoveryFaultSets RecoveryFaultLocations RecoveryResourceBoundary
open CompiledRecoveryAttachment FactoryActiveExtraction FactoryCompiledDitTail
open FactoryNoisyCompiledDitTail FactoryChargedDitTail AddressedFaultSupport QuantumCircuit
open FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ
local notation "phaseMap" => fun z => wordAction (R := R) (syndromePhaseError p z)

theorem wordSupport_single_subset (i : I) (t : Dit) : wordSupport (Pi.single i t) ⊆ {i} := by
  intro j hj
  by_contra hn
  have hji : j ≠ i := fun h => hn (by simp [h])
  exact (mem_wordSupport _ _).mp hj (by rw [Pi.single_eq_of_ne hji])

theorem weight_add_single_le (i : I) (t : Dit) (z : W) :
    hammingNorm (Pi.single i t + z) ≤ phaseBudget {i} z :=
  hammingNorm_add_le_phaseBudget {i} z _ (wordSupport_single_subset i t)

end FTQCLean.AharonovBenOr.FactoryChargedWeylTail

end
