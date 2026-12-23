/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.BankWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HeldWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ProgramMass

/-!
# All live waits during the final bank allocations
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {J : Type} [Fintype J]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "TRef" => TailReference Unit I p
local notation "In" => TailInput Unit I p
local notation "Work" => TailOutput Unit I p
local notation "Probe" => PairedReplacement.Probe I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Bank" => PairedReplacement.Bank I p

local instance allocationWaitMassInst1 : Fintype TRef := inferInstance
local instance allocationWaitMassInst2 : Fintype In := inferInstance
local instance allocationWaitMassInst3 : Fintype Bank := inferInstance
local instance allocationWaitMassInst4 : Fintype Held := inferInstance
local instance allocationWaitMassInst5 : Fintype Work := inferInstance
local instance allocationWaitMassInst6 : DecidableEq TRef := inferInstance
local instance allocationWaitMassInst7 : DecidableEq In := inferInstance
local instance allocationWaitMassInst8 : DecidableEq Bank := inferInstance
local instance allocationWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance allocationWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)


open RecoveryComplementaryHeldWait (Allocation factoryBranch allocationBranch heldBranch)
open RecoveryComplementaryAllocationWait (workspaceWait)
open FactoryHeldRecordClock (finalRecordAllocation_terminal allocatedProbeBranch_terminal)
open FactoryTailChronology (AllocationTick)
open FactoryCopyInstrument (beforeCopies)
open FactoryWorkspaceInstrument (beforeWorkspace beforeWorkspace_isometry)
open FactoryScratchInstrument (swapColumns_isometry)

local notation "Live" => PairedReplacement.Live TRef I p
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

local instance allocationWaitMassInst11 : Fintype Live := inferInstance
local instance allocationWaitMassInst12 : DecidableEq Live := inferInstance

theorem workspace_wait_normal (s : FactoryWorkspaceClock.Final p I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f => workspaceWait (R := Unit) p Src Dual s (M j) f *
      beforeCopies p α ha h₀ e) := by
  have ht := MatrixTP.bankAllocation p s (PairedReplacement.laneSchedule p Src Dual) h
  have hi : (PairedReplacement.copyColumns (I := I) p TRef)ᴴ *
      PairedReplacement.copyColumns (I := I) p TRef = 1 := by
    rw [PairedReplacement.copyColumns_eq]
    exact Matrix.basisInclusion_isIsometry _
  have hu := (ht.untouchedLeft In).start
    (isometry_mul hi (FactoryCopyInstrument.beforeCopies_isometry p α ha h₀ e))
  refine ⟨_, hu.follow (swapColumns_isometry p), ?_⟩
  intro j f
  simp only [workspaceWait, FinalFactoryFault.predicateBranchWithColumns,
    FactoryWorkspaceClock.finalColumns, beforeCopies, Matrix.mul_assoc]

theorem allocation_wait_normal (q : Allocation I p) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => factoryBranch (R := Unit) p α ha h₀ e q (M j)) := by
  rcases q with (s | s) | z
  · exact finalCopy_normal p α ha h₀ e Src Dual _
      ((MatrixTP.copyAllocation p s h).raw Live)
  · exact workspace_wait_normal p α ha h₀ e s M h
  cases z with
  | data t spare i =>
    refine Normal.congr p (held_data p α ha h₀ e .workspace spare i M h) ?_
    intro j f
    dsimp only [factoryBranch, allocationBranch, heldBranch]
    rw [AllocationTick.branch_eq]
  | record t s =>
    refine Normal.congr p (held_record p α ha h₀ e s M h) ?_
    intro j f
    dsimp only [factoryBranch, allocationBranch, heldBranch]
    rw [finalRecordAllocation_terminal]
  | probe t i =>
    refine Normal.congr p (held_probe p α ha h₀ e i M h) ?_
    intro j f
    dsimp only [factoryBranch, allocationBranch, heldBranch]
    rw [allocatedProbeBranch_terminal]

end

end FTQCLean.AharonovBenOr.FactoryMass
