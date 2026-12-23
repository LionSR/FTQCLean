/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CutCalculus

/-!
# Normalization at every gate of the final paired program

A final copy fault is a single replacement matrix between its two
chronological lists. A private compiler fault is at one position of
one predicate lane. Both pass through the same actual swap program.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open RecoveryComplementaryActiveCoverage (Cut)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

local instance programMassInst1 : Fintype TRef := inferInstance
local instance programMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance programMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance programMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance programMassInst5 : Fintype Work := inferInstance
local instance programMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance programMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryCopyInstrument (beforeCopies beforeCopies_isometry afterCopies afterCopies_isometry)
open FactoryWorkspaceInstrument (beforeWorkspace beforeWorkspace_isometry)
open FactoryScratchInstrument (swapColumns_isometry)
open AddressedFaultSupport (eval eval_unitary)
open RecoveryComplementaryProgramWait (ComplementaryTick)
open RecoveryComplementaryProgramActive (Replacement copyCut predicateCut)

local notation "Live" => PairedReplacement.Live TRef I p
local notation "In" => PairedReplacement.Input TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Raw" => I → PairedReplacement.Probe I p
local notation "Bank" => PairedReplacement.Bank I p
local notation "Lane" => PairedReplacement.Lane I p

local instance programMassInst8 : Fintype In := inferInstance
local instance programMassInst9 : Fintype Raw := inferInstance
local instance programMassInst10 : DecidableEq TRef := inferInstance
local instance programMassInst11 : DecidableEq Live := inferInstance
local instance programMassInst12 : DecidableEq In := inferInstance
local instance programMassInst13 : DecidableEq Raw := inferInstance
local instance programMassInst14 : DecidableEq Out := inferInstance
local instance programMassInst15 : DecidableEq Bank := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

theorem swap_normal (t : SelectionTick (I := I) p)
    (M : J → RecoveryComplementaryActiveCoverage.SwapReplacement p t)
    (h : MatrixTP (fun j => (M j).val)) :
    Normal p (fun j f => FinalFactoryFault.branch (R := TRef) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k))
      (.swap (RecoveryComplementarySelectionWait.activeCut p t (M j).val (M j).property)) f *
        beforeCopies p α ha h₀ e) := by
  let K := KrausFamily.mk J (fun j => (M j).val)
  exact Normal.of_prefix p
    (FactorySelectionInstrument.selectionPrefix (R := Unit) p α ha h₀ e t K)
    (FactorySelectionInstrument.selectionPrefix_isTP p α ha h₀ e t h) _
    (fun j => FactorySelectionInstrument.selectionPrefix_branch p α ha h₀ e t K j
      (M j).property)

theorem finalCopy_normal (C D' : Set W)
    (M : J → Matrix (In × Raw) In ℂ) (h : MatrixTP M) :
    Normal p (fun j f => FinalFactoryFault.projectReport (R := TRef) p f *
      (ElementaryReplacement.swapColumns p TRef *
        ((FactoryWorkspaceInstrument.bankIsometry p C D' *
          Matrix.basisInclusion (PairedReplacement.allocateBank p)) * M j)) *
        beforeCopies p α ha h₀ e) := by
  have ht := (h.start (beforeCopies_isometry p α ha h₀ e)).follow
    (afterCopies_isometry p C D')
  refine ⟨_, ht, ?_⟩
  intro j f
  simp only [afterCopies, Matrix.mul_assoc]

theorem finalBank_normal (M : J → Matrix Bank Bank ℂ) (h : MatrixTP M) :
    Normal p (fun j f =>
      FinalFactoryFault.predicateBranchWithProgram p (M j) f * beforeCopies p α ha h₀ e) := by
  have hp : MatrixTP (fun j => (1 : Matrix In In ℂ) ⊗ₖ M j) :=
    withLeftIdentity_isTP In (K := KrausFamily.mk J M) h
  have ht := (hp.start (beforeWorkspace_isometry p α ha h₀ e)).follow
    (swapColumns_isometry p)
  refine ⟨_, ht, ?_⟩
  intro j f
  dsimp only
  rw [← FinalFactoryFault.predicateBranchWithColumns_bank,
    FinalFactoryFault.predicateBranchWithColumns]
  simp only [beforeWorkspace, beforeCopies, Matrix.mul_assoc]

def ProgramTP (t : ComplementaryTick p α h₀ k) (M : J → Replacement p t) : Prop :=
  match t, M with
  | .copy _, M => MatrixTP (fun j => (M j).val)
  | .compiler _, M => MatrixTP (fun j => (M j).val)

theorem program_normal (t : ComplementaryTick p α h₀ k) (M : J → Replacement p t)
    (h : ProgramTP p α h₀ t M) :
    Normal p (fun j => RecoveryComplementaryProgramActive.branch p α ha h₀ e t (M j)) := by
  let C : Set W := zeroLabelCode α h₀ k
  let D' : Set W := reedSolomon α (Fintype.card I - k)
  cases t with
  | copy i =>
    have hm : MatrixTP (fun j => (M j).val) := h
    let xs := PairedReplacement.visits I
    have hc := (hm.copy (xs.take i.val) (xs.drop (i.val + 1))).raw Live
    exact finalCopy_normal p α ha h₀ e C D' _ hc
  | compiler i =>
    have hm : MatrixTP (fun j => (M j).val) := h
    let xs := PairedReplacement.laneSchedule p C D'
    have h₁ := hm.follow (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
      ((xs.drop (i.gate.val + 1)).map FeedbackGate.addressed)))
    have h₂ := h₁.start (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
      ((xs.take i.gate.val).map FeedbackGate.addressed)))
    have hb := h₂.lane (i.activeLane p C D') (fun _ => eval (xs.map FeedbackGate.addressed))
      (fun _ => eval_unitary _)
    exact finalBank_normal p α ha h₀ e _ hb

end

end FTQCLean.AharonovBenOr.FactoryMass
