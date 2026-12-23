/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.InverseWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.BankWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.LaneWaitMass

/-!
# The preliminary private bank, from allocation through the final lane

The raw copies and the compiler workspace start blank. The live
address of the fault determines the complete family inserted between
the fixed preparation of the head and the controlled coupling.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

local instance preWaitInst1 : Fintype TRef := inferInstance
local instance preWaitInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance preWaitInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance preWaitInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance preWaitInst5 : Fintype Work := inferInstance
local instance preWaitInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance preWaitInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryPreliminaryInstrument
open AddressedFaultSupport (eval eval_unitary)

local notation "Spect" => Spectators Unit I p
local notation "Live" => PrivateRejectionFlags.LiveData Spect I p
local notation "H" => Head Unit I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Raw" => PrivateRejectionFlags.Raw I p
local notation "Pre" => WithPreBank Unit I p
local notation "In" => TailInput Unit I p
local notation "Grid" => RepeatedExtraction.Basis I I p
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance preWaitInst8 : Fintype H := inferInstance
local instance preWaitInst9 : Fintype Live := inferInstance
local instance preWaitInst10 : Fintype Pre := inferInstance
local instance preWaitInst11 : Fintype In := inferInstance
local instance preWaitInst12 : DecidableEq W := inferInstance
local instance preWaitInst13 : DecidableEq Spect := inferInstance
local instance preWaitInst14 : DecidableEq Live := inferInstance
local instance preWaitInst15 : DecidableEq H := inferInstance
local instance preWaitInst16 : DecidableEq Pre := inferInstance
local instance preWaitInst17 : DecidableEq TRef := inferInstance
local instance preWaitInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)

open FactoryPreliminaryChronology (finish Idle compileAfterCopy)
open FactoryPreliminaryInstrument (control control_isometry)
open PrivateRejectionFlags (predicateBank laneSchedule copyColumns)

theorem pre_finish (M : J → Matrix Pre H ℂ)
    (h : MatrixTP (fun j => M j * nativeHead p Unit α ha h₀ e 0)) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (finish p α ha h₀ e (M j))) := by
  refine Normal.congr p (corrected_normal (k := k) p α h₀ _
    (h.follow (control_isometry p α ha h₀))) ?_
  intro j f
  simp only [FactoryPreliminaryInstrument.control, Matrix.mul_assoc]
  rfl

theorem pre_copy_wait (M : J → Matrix (H × Raw) H ℂ) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (finish p α ha h₀ e (compileAfterCopy p (predicateBank p Src) * M j))) := by
  refine pre_finish p α ha h₀ e _ ?_
  have ht := (h.start (nativeHead_isometry p α ha h₀ e)).follow (bankProgram_isometry p Src)
  exact ht.congr (fun _ => (Matrix.mul_assoc _ _ _).symm)

theorem pre_bank_wait (M : J → Matrix Bank Bank ℂ) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (finish p α ha h₀ e (compileAfterCopy p (M j) * copyColumns p Live))) := by
  refine pre_finish p α ha h₀ e _ ?_
  refine ((h.untouchedLeft H).start (beforeWorkspace_isometry p α ha h₀ e)).congr ?_
  intro j
  simp only [beforeWorkspace, compileAfterCopy, Matrix.mul_assoc]

theorem pre_allocated_copy (s : FactoryCopyAllocationClock.Preliminary I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (FactoryCopyAllocationClock.preliminaryBranch p α ha h₀ e s (M j))) :=
  pre_copy_wait p α ha h₀ e _ ((MatrixTP.copyAllocation p s h).raw Live)

theorem pre_allocated_work (s : FactoryWorkspaceClock.Preliminary p I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (FactoryWorkspaceClock.preliminaryBranch p α ha h₀ e s (M j))) := by
  refine pre_finish p α ha h₀ e
    (fun j => FactoryWorkspaceClock.preliminaryColumns p s Src (M j) * copyColumns p Live) ?_
  have hi : (copyColumns (I := I) p Live)ᴴ * copyColumns (I := I) p Live = 1 := by
    rw [PrivateRejectionFlags.copyColumns_eq]
    exact Matrix.basisInclusion_isIsometry _
  have hb := MatrixTP.bankAllocation p s (laneSchedule p Src) h
  have ht := (hb.untouchedLeft H).start (isometry_mul hi (nativeHead_isometry p α ha h₀ e))
  exact ht.congr (fun _ => (Matrix.mul_assoc _ _ _).symm)

theorem preliminary_wait_normal (s : Idle p Src) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (s.factoryBranch p α ha h₀ e (M j))) := by
  cases s with
  | copy s => exact pre_copy_wait p α ha h₀ e _ ((MatrixTP.copyIdle p s h).raw Live)
  | compiler s =>
    let gs := laneSchedule p Src
    let t : AddressedLaneClock.Slot (I := I) gs p FeedbackGate.addressed :=
      ⟨⟨s.tick.lane, s.tick.gate⟩, s.lane, s.wire, s.idle⟩
    exact pre_bank_wait p α ha h₀ e _ (MatrixTP.laneIdle p FeedbackGate.addressed t h)

end

end FTQCLean.AharonovBenOr.FactoryMass
