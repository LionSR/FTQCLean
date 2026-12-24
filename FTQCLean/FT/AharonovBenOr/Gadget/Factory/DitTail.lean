/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SUMCompleteness

/-!
# The compiled final dit half

The final dit correction as compiled, and its output with located faults.
-/

open Matrix Finset
open scoped Matrix

/-!
## Compiled final dit tail

An additional clean extraction schedule, with an explicit supplied target
label, removes the residual shift at the active dit SUM. The full physical
output bank is retained. The algebra of the fault cut stays independent of
the correction tail. This file does not charge faults in the appended circuit
or verify the preparation of its additional target bank.
-/

namespace FTQCLean.AharonovBenOr.FactoryCompiledDitTail

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets CompiledRecoveryAttachment
open FactoryActiveExtraction FactoryPhaseSUMCompleteness FactoryTerminalWeylBudget
open FactoryTargetPairCompleteness FactorySingleTargetBudget FactoryInitialization FactoryTargetPair
open FactoryDecodedTailCompleteness FactoryTerminalPhysicalWait RecoveryResourceBoundary
open FTQCLean.RecordedKraus
open QuantumCircuit AddressedFaultSupport FeedbackGate
open FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- Select the entire physical bank of a single extraction stage, retaining
the original reference and data labels. -/
noncomputable def ditBank (u : Env) : (R × Out → ℂ) →ₗ[ℂ] Joint where
  toFun v y := v (y.1, outputSplit.symm (y.2, u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Native

variable [Fintype R] [DecidableEq R]

end Native

end FTQCLean.AharonovBenOr.FactoryCompiledDitTail

/-!
## Located output of a noisy appended dit half

Here the preceding dit and phase halves are clean. A fault in the appended
circuit can leave a physical error even when the earlier reports are clean.
The conclusion retains the error sector instead of applying an ideal decoder.
-/

namespace FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations CompiledRecoveryAttachment
open FactoryActiveExtraction FactoryCompiledDitTail FactoryTerminalWeylBudget
open FactoryPhaseSUMCompleteness FactoryDecodedTailCompleteness RecoveryResourceBoundary
open FTQCLean.RecordedKraus FTQCLean.CircuitGram
open QuantumCircuit AddressedFaultSupport FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "In" => Input I p
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- The supplied-target block evaluates the actual chronological matrices.
No data-dependent promise is used in defining this linear map. -/
noncomputable def historyDit {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W) :
    Joint →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b (evalHistory H.steps) (evalHistory T.steps)

/-- The prior clean two halves with both actual physical banks kept.
The fault in the appended half is not charged to this prefix. -/
noncomputable def cleanPrefixBank (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (u : Banks) :
    Joint →ₗ[ℂ] Joint :=
  (phaseBank sZ D qZ c bZ u).comp (ditRun p sX C qX bX)

section Gram

variable [Fintype R]

end Gram

/-- Evaluation certificates tie the complete families to the specified
chronological extraction and correction schedules. Indices are unchanged
by this certification, including the conditioning on earlier banks. -/
structure AppendedHistories (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (waits : List (PrivateReports.Site I p)) where
  extraction : Banks → KrausFamily In In
  terminal : ∀ u, (extraction u).Index → KrausFamily Out Out
  extractHistory : ∀ u, (extraction u).Index → ExtractionHistory s p
  terminalHistory : ∀ u (a : (extraction u).Index), (terminal u a).Index →
    TailHistory C q s.order waits
  extract_eval : ∀ u a, (extraction u).op a = evalHistory (extractHistory u a).steps
  terminal_eval : ∀ u a t, (terminal u a).op t = evalHistory (terminalHistory u a t).steps
  extract_tp : ∀ u, (extraction u).IsTP
  terminal_tp : ∀ u a, (terminal u a).IsTP

/-- Full bank slice of a certified instrument; no comparison with an
idealized transcript occurs in the index. -/
noncomputable def AppendedHistories.branch {s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env) : Joint →ₗ[ℂ] Joint :=
  (ditBank z).comp
    ((runHalfInput C b ((L.extraction u).op a) ((L.terminal u a).op t)).comp
      (cleanPrefixBank sX sZ C D qX qZ c bX bZ u))

end FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail
