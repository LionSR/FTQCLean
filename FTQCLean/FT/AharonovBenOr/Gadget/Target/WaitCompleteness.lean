/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.LocalCompleteness

/-!
# Normalization at the late waits

Trace preservation for one arbitrary wait in the coupling, the private banks, the paired program,
the selection and the inverse layer.
-/

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

section

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)

section

open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

/-!
## Inverse-clock idles and retained payloads

The first word sees the actual prefix and suffix of the inverse
Fourier layer. A spectator commutes through the suffix, leaving a
one-port complete family on the retained tensor factor.
-/

section

local instance inverseWaitMassInst1 : Fintype TRef := inferInstance
local instance inverseWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance inverseWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance inverseWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance inverseWaitMassInst5 : Fintype Work := inferInstance
local instance inverseWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance inverseWaitMassInst7 : Fintype JunkI := inferInstance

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

local instance inverseWaitMassInst8 : Fintype H := inferInstance
local instance inverseWaitMassInst9 : Fintype Live := inferInstance
local instance inverseWaitMassInst10 : Fintype Pre := inferInstance
local instance inverseWaitMassInst11 : Fintype In := inferInstance
local instance inverseWaitMassInst12 : DecidableEq W := inferInstance
local instance inverseWaitMassInst13 : DecidableEq Spect := inferInstance
local instance inverseWaitMassInst14 : DecidableEq Live := inferInstance
local instance inverseWaitMassInst15 : DecidableEq H := inferInstance
local instance inverseWaitMassInst16 : DecidableEq Pre := inferInstance
local instance inverseWaitMassInst17 : DecidableEq TRef := inferInstance
local instance inverseWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)
open FactoryInverseClock
open RecoveryFaultLocations (FourierDirection)
open PairedReplacement (Probe)

local notation "Rest" => FirstRest Unit I p
local notation "Free" => W × Probe I p

local instance inverseWaitMassInst19 : DecidableEq (PreBank I p) := inferInstance
local instance inverseWaitMassInst20 : Fintype Rest := inferInstance
local instance inverseWaitMassInst21 : DecidableEq Rest := inferInstance
local instance inverseWaitMassInst22 : Fintype (Probe I p) := inferInstance
local instance inverseWaitMassInst23 : DecidableEq (Probe I p) := inferInstance
local instance inverseWaitMassInst24 : Fintype Free := inferInstance
local instance inverseWaitMassInst25 : DecidableEq Free := inferInstance
local instance inverseWaitMassInst26 : Fintype (Free × TRef) := inferInstance
local instance inverseWaitMassInst27 : DecidableEq (Free × TRef) := inferInstance

theorem corrected_normal (M : J → Matrix Pre Unit ℂ) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (fun f => elementaryTail p Src (reedSolomon α (2 * k + 1)) f (M j))) := by
  refine Normal.congr p (tail_normal p Src Dual M h) ?_
  exact fun j f => (recompile_elementaryTail p Src (reedSolomon α (2 * k + 1)) Dual
    (M j) f).symm

theorem inverse_spectator (cut : Cut I) (M : J → Matrix Rest Rest ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => heldWait p (polynomialFourierWeights p α ha h₀) cut (M j) *
      inverseInput (R := Unit) p α ha h₀ e) := by
  have hr : MatrixTP (fun j => restOp (R := Unit) p (M j)) :=
    (h.untouchedLeft W).layout (focusFirst p) (focusFirst p)
  have hc := isometry_mul (prepare_control_iso p Src 1) (nativeHead_isometry p α ha h₀ e)
  have hi := isometry_mul (undoFirst_isometry p (polynomialFourierWeights p α ha h₀)) hc
  refine (hr.start hi).congr ?_
  intro j
  rw [heldWait_push, Matrix.mul_assoc]
  rfl

theorem inverse_first (s : FirstSlot I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ (s.branch p α ha h₀ e (M j))) := by
  let w := polynomialFourierWeights p α ha h₀
  let T := fun j => replacement p w s.cut s.coordinate (M j)
  have ht : MatrixTP T := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp
      (FourierDirection.inverse.factor_unitary (w s.coordinate))
    dsimp only [T, replacement]
    split_ifs
    · exact h.start hu
    exact h.follow hu
  refine Normal.congr p (corrected_normal (k := k) p α h₀ _
    (inverse_tp p α ha h₀ e s.coordinate T ht)) ?_
  intro j f
  have hu (v : W) : s.branch (R := Unit) p α ha h₀ e (M j) v =
      elementaryTail p Src (reedSolomon α (2 * k + 1)) v
        (inverseGateBeforeTail p α ha h₀ e s.coordinate (T j)) := by
    rw [FirstSlot.branch, firstWait_eq]
    rfl
  rw [funext hu]

theorem inverse_record (cut : Cut I) (s : RecordWire p I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (recordBranch p α ha h₀ e cut (s.op p (M j)))) := by
  have hr : MatrixTP (fun j => refOnRest (R := Unit) p (s.op p (M j))) := by
    unfold refOnRest
    exact ((record_tp p s M h).untouchedLeft Free).layout _ _
  exact corrected_normal (k := k) p α h₀ _ (inverse_spectator p α ha h₀ e cut _ hr)

theorem inverse_probe (cut : Cut I) (i : Bool × I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (probeBranch p α ha h₀ e cut i (M j))) := by
  have hr : MatrixTP (fun j => probeWait (R := Unit) p i (M j)) := by
    unfold probeWait payloadOnRest
    exact (((h.put i).untouchedLeft W).untouchedRight TRef).layout _ _
  exact corrected_normal (k := k) p α h₀ _ (inverse_spectator p α ha h₀ e cut _ hr)

theorem inverse_spare (cut : Cut I) (i : I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (spareBranch p α ha h₀ e cut i (M j))) := by
  have hr : MatrixTP (fun j => spareWait (R := Unit) p i (M j)) := by
    unfold spareWait payloadOnRest
    exact (((h.put i).untouchedRight (Probe I p)).untouchedRight TRef).layout _ _
  exact corrected_normal (k := k) p α h₀ _ (inverse_spectator p α ha h₀ e cut _ hr)

theorem inverse_wait_normal (s : Idle p I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ (s.branch p α ha h₀ e (M j))) := by
  cases s with
  | first s => exact inverse_first p α ha h₀ e s M h
  | probe t i => exact inverse_probe p α ha h₀ e t i M h
  | spare t i => exact inverse_spare p α ha h₀ e t i M h
  | record t w => exact inverse_record p α ha h₀ e t w M h

end

/-!
## Shared early- and inverse-lifetime channels

A retained record, a second-word wire or a spare wire may already
be idle many ticks before the inverse layer starts. The exact branch
transport identifies its channel with the same physical payload at
the entry to that layer.
-/

section

local instance retainedWaitMassInst1 : Fintype TRef := inferInstance
local instance retainedWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance retainedWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance retainedWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance retainedWaitMassInst5 : Fintype Work := inferInstance
local instance retainedWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance retainedWaitMassInst7 : Fintype JunkI := inferInstance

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

local instance retainedWaitMassInst8 : Fintype H := inferInstance
local instance retainedWaitMassInst9 : Fintype Live := inferInstance
local instance retainedWaitMassInst10 : Fintype Pre := inferInstance
local instance retainedWaitMassInst11 : Fintype In := inferInstance
local instance retainedWaitMassInst12 : DecidableEq W := inferInstance
local instance retainedWaitMassInst13 : DecidableEq Spect := inferInstance
local instance retainedWaitMassInst14 : DecidableEq Live := inferInstance
local instance retainedWaitMassInst15 : DecidableEq H := inferInstance
local instance retainedWaitMassInst16 : DecidableEq Pre := inferInstance
local instance retainedWaitMassInst17 : DecidableEq TRef := inferInstance
local instance retainedWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)
open FactoryInverseClock (RecordWire)

theorem early_record (A : J → Branches) (s : RecordWire p I)
    (M : J → DitOp) (h : MatrixTP M)
    (hA : ∀ j f, A j f = ElementaryReplacement.refOutOp p (s.op p (M j)) *
      nativeFactoryBranch p Unit α ha h₀ e 0 f) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ (A j)) := by
  let c : FactoryInverseClock.Cut I := ⟨0, by omega⟩
  refine Normal.congr p (inverse_record p α ha h₀ e c s M h) ?_
  intro j f
  rw [funext (hA j), funext (FactoryInverseClock.recordBranch_terminal
    (R := Unit) p α ha h₀ e c (s.op p (M j)))]

theorem early_payload (z : FactoryEarlyLifetimes.Slot p Src) (i : I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (z.branch p α ha h₀ e i (M j))) := by
  let c : FactoryInverseClock.Cut I := ⟨0, by omega⟩
  cases hw : z.wire p with
  | second =>
    refine Normal.congr p (inverse_probe p α ha h₀ e c (false, i) M h) ?_
    intro j f
    have he (v : W) : z.branch (R := Unit) p α ha h₀ e i (M j) v =
        FactoryInverseClock.probeBranch p α ha h₀ e c (false, i) (M j) v := by
      simpa only [hw] using z.branch_eq (R := Unit) p α ha h₀ e i (M j) v
    rw [funext he]
  | spare =>
    refine Normal.congr p (inverse_spare p α ha h₀ e c i M h) ?_
    intro j f
    have he (v : W) : z.branch (R := Unit) p α ha h₀ e i (M j) v =
        FactoryInverseClock.spareBranch p α ha h₀ e c i (M j) v := by
      simpa only [hw] using z.branch_eq (R := Unit) p α ha h₀ e i (M j) v
    rw [funext he]

end

end

end

/-!
## Normalization at every gate of the final paired program

A final copy fault is a single replacement matrix between its two
chronological lists. A private compiler fault is at one position of
one predicate lane. Both pass through the same actual swap program.
-/

section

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

end

end

/-!
## Channels on live data, reference records and probes in the final bank

Transport each local operation either to the actual paired input or
to a retained output wire. No assumption on the flag values is used.
-/

section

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

local instance heldWaitMassInst1 : Fintype TRef := inferInstance
local instance heldWaitMassInst2 : Fintype In := inferInstance
local instance heldWaitMassInst3 : Fintype Bank := inferInstance
local instance heldWaitMassInst4 : Fintype Held := inferInstance
local instance heldWaitMassInst5 : Fintype Work := inferInstance
local instance heldWaitMassInst6 : DecidableEq TRef := inferInstance
local instance heldWaitMassInst7 : DecidableEq In := inferInstance
local instance heldWaitMassInst8 : DecidableEq Bank := inferInstance
local instance heldWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance heldWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryCopyInstrument (beforeCopies beforeCopies_isometry)
open FactoryClockedIdle (heldOutputOp heldOutput_commutes_report)
open FactoryTailChronology (dataWaitOp dataLayout waitingBranch HoldCut)
open ElementaryReplacement (replacementBranch refInOp refOutOp)
open RecoveryComplementaryFactory (cleanBeforeReadout)

local notation "Live" => PairedReplacement.Live TRef I p
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

local instance heldWaitMassInst11 : Fintype Live := inferInstance
local instance heldWaitMassInst12 : DecidableEq Live := inferInstance

theorem held_input (M : J → Matrix In In ℂ) (h : MatrixTP M) :
    Normal p (fun j f => replacementBranch p TRef Src Dual f * M j *
      beforeCopies p α ha h₀ e) := by
  let U := ElementaryReplacement.prepareAndReplace p TRef Src Dual
  have hu : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work In _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  refine ⟨_, (h.start (beforeCopies_isometry p α ha h₀ e)).follow hu, ?_⟩
  intro j f
  simp only [replacementBranch, FinalFactoryFault.projectReport, U, Matrix.mul_assoc]

theorem held_data (c : HoldCut (I := I)) (spare : Bool) (i : I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f => waitingBranch (R := TRef) p Src Dual c
      (dataWaitOp p spare i (M j)) f * beforeCopies p α ha h₀ e) := by
  have hi : MatrixTP (fun j => dataWaitOp (R := TRef) p spare i (M j)) :=
    (h.put i).lift (dataLayout p spare) (dataLayout p spare)
  refine Normal.congr p (held_input p α ha h₀ e _ (hi.untouchedRight Probe)) ?_
  intro j f
  exact congrArg (· * beforeCopies p α ha h₀ e)
    (FactoryTailChronology.waitingBranch_at_input p Src Dual c _ f).symm

local instance recordInputDec : DecidableEq (PairedReplacement.Input Unit I p) := inferInstance
local instance recordInputFin : Fintype (PairedReplacement.Input Unit I p) := inferInstance

theorem held_record (s : FactoryInverseClock.RecordWire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f => refOutOp p (s.op (R := Unit) p (M j)) *
      replacementBranch p TRef Src Dual f * beforeCopies p α ha h₀ e) := by
  have hi : MatrixTP (fun j => refInOp (I := I) p (s.op (R := Unit) p (M j))) :=
    ((record_tp p s M h).untouchedLeft (PairedReplacement.Input Unit I p)).layout
      (ElementaryReplacement.refInput p) (ElementaryReplacement.refInput p)
  refine Normal.congr p (held_input p α ha h₀ e _ hi) ?_
  intro j f
  simp only [ElementaryReplacement.replacementBranch_ref_transport]

theorem held_probe (i : Bool × I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f =>
      heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op (R := Unit) p (M j)) *
        replacementBranch p TRef Src Dual f * beforeCopies p α ha h₀ e) := by
  have ht := held_output_tp p _ (held_tp p (.probe i) M h)
  refine ⟨_, ht.start (cleanBeforeReadout_isometry p α ha h₀ e), ?_⟩
  intro j f
  have hc := heldOutput_commutes_report (R := Unit) p
    ((FactorySelectionLifetime.Wire.probe i).op p (M j)) f
  simp only [cleanBeforeReadout, replacementBranch, beforeCopies, ← Matrix.mul_assoc, hc.eq]
  rfl

end

end

end FTQCLean.AharonovBenOr.FactoryMass

end

/-!
## All waits during the conditional-selection phase

An idle during scratch allocation acts on the actual live subset.
The proven completion identity for that subset moves it onto the
grid once. A held probe, workspace or earlier record remains a
spectator of the later operations, including the flag projection.
-/

section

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

local instance selectionWaitMassInst1 : Fintype TRef := inferInstance
local instance selectionWaitMassInst2 : Fintype In := inferInstance
local instance selectionWaitMassInst3 : Fintype Bank := inferInstance
local instance selectionWaitMassInst4 : Fintype Held := inferInstance
local instance selectionWaitMassInst5 : Fintype Work := inferInstance
local instance selectionWaitMassInst6 : DecidableEq TRef := inferInstance
local instance selectionWaitMassInst7 : DecidableEq In := inferInstance
local instance selectionWaitMassInst8 : DecidableEq Bank := inferInstance
local instance selectionWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance selectionWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open AddressedFaultSupport (Gate eval eval_unitary)
open FactorySelectionInstrument (workHom work_conjTranspose beforeGrid beforeGrid_isometry)
open FactorySelectionLifetime (waitBranch waitBranch_terminal)
open FactoryClockedIdle (heldOutputOp heldOutput_commutes_report)
open FactoryCopyInstrument (beforeCopies)
open RecoveryComplementarySelectionWait (Wait branch)

local notation "Grid" => ElementarySwap.Basis I p
local notation "Sites" => ElementarySwap.Site I

theorem MatrixTP.idle {S G : Type} [Fintype S] [DecidableEq S]
    {live : Finset S} {address : G → Gate (fun _ : S => D)} {gs : List G}
    (s : AddressedIdle.Slot live address gs) {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => s.run (ManyBody.placeAt (X := fun _ : S => D) s.wire (M j))) := by
  have ht := (h.put s.wire).follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary ((gs.drop (s.tick.val + 1)).map address)))
  refine (ht.start (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary ((gs.take (s.tick.val + 1)).map address)))).congr ?_
  exact fun j => (s.run_eq _).symm

theorem grid_normal (M : J → Matrix Grid Grid ℂ) (h : MatrixTP M) :
    Normal p (fun j f => FinalFactoryFault.projectReport (R := TRef) p f *
      (FinalFactoryFault.workOp p (M j) * beforeGrid p α ha h₀ e)) := by
  have hp : MatrixTP (fun j => FinalFactoryFault.workOp (R := TRef) p (M j)) :=
    placeFamily_isTP (workHom (R := Unit) p) (fun v => (work_conjTranspose p v).symm)
      (K := KrausFamily.mk J M) h
  exact ⟨_, hp.start (beforeGrid_isometry p α ha h₀ e), fun _ _ => rfl⟩

theorem scratch_normal (s : FactoryScratchClock.Slot I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f => s.branch (R := Unit) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) (M j) f * beforeCopies p α ha h₀ e) := by
  have hp := (h.put s.site).follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (ElementarySwap.addressedSteps p (ElementaryReplacement.coordinates I))))
  obtain ⟨L, hl, he⟩ := grid_normal p α ha h₀ e _ hp
  refine ⟨L, hl, ?_⟩
  intro j f
  simp only [he, FactoryScratchClock.Slot.branch, FactoryScratchClock.Slot.workColumns_eq,
    beforeGrid, beforeCopies, Matrix.mul_assoc]

theorem held_wait_normal (t : FactorySelectionLifetime.Tick p I)
    (w : FactorySelectionLifetime.Wire p I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j f => waitBranch p t (w.op (R := Unit) p (M j)) f *
      (PairedReplacement.prepare p TRef (zeroLabelCode α h₀ k)
        (reedSolomon α (Fintype.card I - k)) * beforeCopies p α ha h₀ e)) := by
  have hp := held_output_tp p _ (held_tp p w M h)
  refine ⟨_, hp.start (cleanBeforeReadout_isometry p α ha h₀ e), ?_⟩
  intro j f
  have hc := heldOutput_commutes_report (R := Unit) p (w.op p (M j)) f
  simp only [waitBranch_terminal, RecoveryComplementaryFactory.cleanBeforeReadout,
    ElementaryReplacement.prepareAndReplace, beforeCopies, ← Matrix.mul_assoc, hc.eq]

theorem grid_branch (M : J → Matrix Grid Grid ℂ) (h : MatrixTP M) :
    Normal p (fun j f => FinalFactoryFault.swapBranchWithProgram (R := TRef) p
      (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) (M j) f *
        beforeCopies p α ha h₀ e) := by
  obtain ⟨L, hl, he⟩ := grid_normal p α ha h₀ e M h
  refine ⟨L, hl, ?_⟩
  intro j f
  rw [he]
  simp only [FinalFactoryFault.swapBranchWithProgram, beforeGrid, beforeCopies, Matrix.mul_assoc]
  rfl

theorem selection_wait_normal (q : Wait (I := I) p)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => branch (R := Unit) p α ha h₀ e q (M j)) := by
  cases q with
  | inl t =>
    cases t with
    | selectionPort s => exact scratch_normal p α ha h₀ e s M h
    | record i w => exact held_wait_normal p α ha h₀ e (.scratch i) w M h
  | inr t =>
    cases t with
    | addressed s => exact grid_branch p α ha h₀ e _ (MatrixTP.idle p s h)
    | record i w => exact held_wait_normal p α ha h₀ e (.selection i) w M h

end

end FTQCLean.AharonovBenOr.FactoryMass

end

/-!
## Local completeness during allocated copies and arithmetic

For the running copy matrix we install blank targets before the
program and retain both outputs. A lane-bank slot may be on the
active lane or on any other lane.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryMass

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RepeatedExtraction (wordBasis)
open AddressedFaultSupport (Gate eval_unitary)
open AddressedLaneClock (run run_eq_lanes)

noncomputable section

variable {J : Type} [Fintype J] {I : Type} [Fintype I] [DecidableEq I]
  {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "Grid" => RepeatedExtraction.Basis I B p

theorem MatrixTP.copyIdle {vs : List (B × I)} (s : FactoryClockedIdle.CopySlot p vs)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => FactoryClockedIdle.copyIdleColumns p s
      (ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site I B => D) s.wire (M j))) := by
  let L : J → Matrix Grid Grid ℂ := fun j =>
    s.run (ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site I B => D) s.wire (M j))
  have hl : MatrixTP L := MatrixTP.idle p s h
  have hi := hl.start (Matrix.basisInclusion_isIsometry (FactoryCopyInstrument.inputEmbedding p))
  let K := KrausFamily.mk J (fun j => L j *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p))
  have hk : (reindexOutput K (wordBasis (p := p)).symm).IsTP :=
    reindexOutput_isTP hi _
  refine MatrixTP.congr (M := fun j => (reindexOutput K (wordBasis (p := p)).symm).op j) hk ?_
  intro j
  ext y x
  change (L j * Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p) :
    Matrix Grid (I → D) ℂ) ((wordBasis (p := p)).symm y) x = _
  rw [Matrix.mul_basisInclusion_apply]
  rfl

variable {S G : Type} [Fintype S] [DecidableEq S]

local instance laneFin : Fintype (S → D) := inferInstance
local instance laneDec : DecidableEq (S → D) := inferInstance
local instance bankFin : Fintype (I → S → D) := inferInstance
local instance bankDec : DecidableEq (I → S → D) := inferInstance

theorem laneBank_isometry (address : G → Gate (fun _ : S => ZMod p)) (gs : List (I × G)) :
    (AddressedLaneClock.run (I := I) (S := S) p address gs)ᴴ *
      AddressedLaneClock.run (I := I) (S := S) p address gs = 1 := by
  rw [run_eq_lanes]
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.piKronecker_mem_unitaryGroup
    (fun _ => eval_unitary _))

theorem MatrixTP.laneIdle (address : G → Gate (fun _ : S => ZMod p)) {gs : List G}
    (s : AddressedLaneClock.Slot (I := I) (S := S) gs p address)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => AddressedLaneClock.Slot.run (I := I) (S := S) gs p address s (M j)) := by
  have hl := (h.put s.wire).lane s.lane (fun _ => 1) (fun _ => one_mem _)
  exact (hl.follow (laneBank_isometry p address (s.tick.after gs))).start
    (laneBank_isometry p address (s.tick.before gs))

end

end FTQCLean.AharonovBenOr.FactoryMass

end

/-!
## A single complete idle before, within or after the coupling grid

The cut uses the literal word ordering of the compiler, including
waits on the active lane outside the gate's ports. The coupling
registers are then returned to the five-word layout.
-/

section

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

local instance couplingWaitMassInst1 : Fintype TRef := inferInstance
local instance couplingWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance couplingWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance couplingWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance couplingWaitMassInst5 : Fintype Work := inferInstance
local instance couplingWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance couplingWaitMassInst7 : Fintype JunkI := inferInstance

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

local instance couplingWaitMassInst8 : Fintype H := inferInstance
local instance couplingWaitMassInst9 : Fintype Live := inferInstance
local instance couplingWaitMassInst10 : Fintype Pre := inferInstance
local instance couplingWaitMassInst11 : Fintype In := inferInstance
local instance couplingWaitMassInst12 : DecidableEq W := inferInstance
local instance couplingWaitMassInst13 : DecidableEq Spect := inferInstance
local instance couplingWaitMassInst14 : DecidableEq Live := inferInstance
local instance couplingWaitMassInst15 : DecidableEq H := inferInstance
local instance couplingWaitMassInst16 : DecidableEq Pre := inferInstance
local instance couplingWaitMassInst17 : DecidableEq TRef := inferInstance
local instance couplingWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)
open FactoryFrontierClock (CouplingCut HeldCut)
open ElementaryCoupling (cellSteps Local laneGrid)
open FlaggedCoupling (Port)

local notation "Addr" => ElementarySwap.GateSpec.addressed p
local notation "Program" => AddressedLaneClock.schedule (I := I) (cellSteps p)
local notation "Cells" => I → Local p

local instance couplingWaitMassInst19 : Fintype (Local p) := inferInstance
local instance couplingWaitMassInst20 : DecidableEq (Local p) := inferInstance
local instance couplingWaitMassInst21 : Fintype Cells := inferInstance
local instance couplingWaitMassInst22 : DecidableEq Cells := inferInstance

theorem coupling_run_idle (s : CouplingCut p I) (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.run p (M j)) := by
  have hu := laneBank_isometry p Addr Program
  cases s with
  | entry i a => exact ((h.put a.port).lane i (fun _ => 1) (fun _ => one_mem _)).follow hu
  | idle t => exact MatrixTP.laneIdle p Addr t h
  | exit i a => exact ((h.put a).lane i (fun _ => 1) (fun _ => one_mem _)).start hu

theorem coupling_wait_normal (s : CouplingCut p I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (s.branch p α ha h₀ e (M j))) := by
  have hl := coupling_run_idle p s M h
  have hg : MatrixTP (fun j => s.operator (R := Unit) p (M j)) := by
    unfold CouplingCut.operator couplingOp
    have hx := hl.layout (laneGrid (I := I) p) (laneGrid (I := I) p)
    exact (hx.layout _ _).lift (couplingRegisters p) (couplingRegisters p)
  have hc : (PrivateRejectionFlags.prepare (I := I) p Live Src)ᴴ *
      PrivateRejectionFlags.prepare (I := I) p Live Src = 1 := by
    rw [PrivateRejectionFlags.prepare_eq]
    exact Matrix.basisInclusion_isIsometry _
  have ht := hg.start (isometry_mul hc (nativeHead_isometry p α ha h₀ e))
  exact corrected_normal (k := k) p α h₀ _
    (ht.follow (undoFirst_isometry p (polynomialFourierWeights p α ha h₀)))

theorem coupling_held_normal (s : HeldCut p Src) (a : FactoryFrontierClock.DataPort) (i : I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (s.branch p α ha h₀ e a i (M j))) := by
  refine Normal.congr p (coupling_wait_normal p α ha h₀ e (.entry i a) M h) ?_
  intro j f
  rw [funext (s.branch_eq_entry (R := Unit) p α ha h₀ e a i (M j))]

end

end FTQCLean.AharonovBenOr.FactoryMass

end

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

/-!
## Normalization of the four physical steps in the conditional coupling

Separate the active cell in the actual `evalLayer` product. The other
cells remain unitary. Insert the local replacement between the exact
addressed prefix and suffix before placing the resulting cell.
-/

section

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

local instance couplingMassInst1 : Fintype TRef := inferInstance
local instance couplingMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance couplingMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance couplingMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance couplingMassInst5 : Fintype Work := inferInstance
local instance couplingMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance couplingMassInst7 : Fintype JunkI := inferInstance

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
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance couplingMassInst8 : Fintype H := inferInstance
local instance couplingMassInst9 : Fintype Live := inferInstance
local instance couplingMassInst10 : Fintype Pre := inferInstance
local instance couplingMassInst11 : Fintype In := inferInstance
local instance couplingMassInst12 : DecidableEq W := inferInstance
local instance couplingMassInst13 : DecidableEq Spect := inferInstance
local instance couplingMassInst14 : DecidableEq Live := inferInstance
local instance couplingMassInst15 : DecidableEq H := inferInstance
local instance couplingMassInst16 : DecidableEq Pre := inferInstance
local instance couplingMassInst17 : DecidableEq TRef := inferInstance
local instance couplingMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FlaggedCoupling (geometry System Grid Port cellMatrix CellMatrix evalLayer replaceAt)
open ElementaryCoupling (CellFault LocalMatrix)
open ElementarySwap (GateSpec)

local notation "Sys" => System I p
local notation "Wire" => (W × W) × W

private def remaining (l : List I) : Matrix (Grid I p) (Grid I p) ℂ :=
  (l.map fun i => ManyBody.place (X := Sys) ((geometry I).cell i)
    (cellMatrix p i 1)).prod

private theorem remaining_unitary (l : List I) :
    remaining p l ∈ Matrix.unitaryGroup (Grid I p) ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih =>
    change ManyBody.place (X := Sys) ((geometry I).cell i) (cellMatrix p i 1) *
      remaining p l ∈ _
    exact mul_mem (ManyBody.place_mem_unitaryGroup
      (Qudit.permMatrix_mem_unitaryGroup _)) ih

private theorem layer_cut (i : I) (M : CellMatrix p i) :
    evalLayer p (replaceAt p (fun j => cellMatrix p j 1) i M) =
      ManyBody.place (X := Sys) ((geometry I).cell i) M *
        remaining p ((univ : Finset I).erase i).toList := by
  let l := ((univ : Finset I).erase i).toList
  have hn : i ∉ l := by simp [l]
  have hall (j : I) : j ∈ i :: l := by by_cases h : j = i <;> simp [h, l]
  rw [FlaggedCoupling.evalLayer_prod p _ (i :: l)
    (List.nodup_cons.mpr ⟨hn, nodup_toList _⟩) hall, List.map_cons, List.prod_cons]
  have he : replaceAt p (fun j => cellMatrix p j 1) i M i = M := by simp [replaceAt]
  rw [he]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_))
  intro j hj
  have hij : i ≠ j := fun e => hn (e ▸ hj)
  simp [replaceAt, hij]

theorem layer_tp (i : I) (M : J → CellMatrix p i) (h : MatrixTP M) :
    MatrixTP (fun j => evalLayer p (replaceAt p (fun l => cellMatrix p l 1) i (M j))) := by
  have hp := h.region ((geometry I).cell i)
  refine (hp.start (Matrix.mem_unitaryGroup_iff'.mp
    (remaining_unitary p ((univ : Finset I).erase i).toList))).congr ?_
  exact fun j => (layer_cut p i (M j)).symm

theorem coupling_tp (i : I) (M : J → CellMatrix p i) (h : MatrixTP M) :
    MatrixTP (fun j => couplingCellBeforeTail (R := Unit) p α ha h₀ e i (M j)) := by
  have hl := layer_tp p i M h
  have hgrid : MatrixTP (fun j => nativeControlWithCell (R := Unit) p 1 i (M j)) := by
    unfold nativeControlWithCell couplingOp
    exact (hl.layout _ _).lift (couplingRegisters p) (couplingRegisters p)
  have hc : (PrivateRejectionFlags.prepare (I := I) p Live (zeroLabelCode α h₀ k))ᴴ *
      PrivateRejectionFlags.prepare (I := I) p Live (zeroLabelCode α h₀ k) = 1 := by
    rw [PrivateRejectionFlags.prepare_eq]
    exact Matrix.basisInclusion_isIsometry _
  exact (hgrid.start (isometry_mul hc (nativeHead_isometry p α ha h₀ e))).follow
    (undoFirst_isometry p (polynomialFourierWeights p α ha h₀))

theorem elementary_tp (i : I) (d : J → CellFault p)
    (u v : List (GateSpec Port p)) (hu : ∀ j, (d j).before = u) (hv : ∀ j, (d j).after = v)
    (h : MatrixTP (fun j => (d j).replacement)) :
    MatrixTP (fun j => elementaryGateBeforeTail (R := Unit) p α ha h₀ e i (d j)) := by
  have hs := h.follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (v.map (GateSpec.addressed p))))
  have ht := hs.start (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (u.map (GateSpec.addressed p))))
  have hm : MatrixTP (fun j => (d j).cellMatrix p i) := by
    refine (ht.layout (FlaggedCoupling.cellBasis p i) (FlaggedCoupling.cellBasis p i)).congr ?_
    intro j
    rw [ElementaryCoupling.CellFault.cellMatrix_eq, hu, hv]
    rfl
  refine (coupling_tp p α ha h₀ e i _ hm).congr ?_
  exact fun j => (elementaryGateBeforeTail_eq p α ha h₀ e i (d j)).symm

end

end

/-!
## One idle among fresh raw or private-workspace allocations

A wire already present in the allocated prefix is a real one-dit port.
The blank-completion identity factors its matrix through the full
bank. The same allocation isometry works for every Kraus label.
-/

section

open AddressedFaultSupport (eval eval_unitary)
open RepeatedExtraction (faultColumns addressedExtraction)
open FactoryWorkspaceClock (laneInput)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {J : Type} [Fintype J] {I : Type} [Fintype I] [DecidableEq I]
  {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ

theorem MatrixTP.copyAllocation {vs : List (B × I)} (s : FactoryCopyAllocationClock.Slot vs)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => FactoryCopyAllocationClock.Slot.columns p s (M j)) := by
  refine ((h.put s.site).copy [] vs).congr ?_
  intro j
  ext y x
  rw [FactoryCopyAllocationClock.Slot.columns, BankAllocationClock.columns_apply]
  simp only [faultColumns, Matrix.of_apply, show addressedExtraction (p := p)
    ([] : List (B × I)) = [] from rfl, eval, Matrix.mul_one]
  rfl

local notation "Sites" => PrivateRejectionFlags.CompilerSite B p
local notation "Lane" => Sites → D
local notation "Raw" => B → D

local instance workspaceLaneDec : DecidableEq Lane := inferInstance
local instance workspaceLaneFin : Fintype Lane := inferInstance
local instance workspaceRawDec : DecidableEq Raw := inferInstance
local instance workspaceRawFin : Fintype Raw := inferInstance
local instance workspaceBankDec : DecidableEq (I → Lane) := inferInstance
local instance workspaceBankFin : Fintype (I → Lane) := inferInstance

def blankLanes : (I → Raw) ↪ (I → Lane) where
  toFun x l := laneInput p (x l)
  inj' _ _ h := funext (fun l => (laneInput p).injective (congrFun h l))

theorem MatrixTP.bankAllocation (s : FactoryWorkspaceClock.Slot p I B)
    (gs : List (FeedbackGate Sites p)) {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => s.bankColumns p gs (M j)) := by
  let U := eval (gs.map FeedbackGate.addressed)
  have hu : U ∈ Matrix.unitaryGroup Lane ℂ := eval_unitary _
  have hx := (h.put s.site.2).follow (Matrix.mem_unitaryGroup_iff'.mp hu)
  have hb := hx.lane s.site.1 (fun _ => U) (fun _ => hu)
  refine (hb.start (Matrix.basisInclusion_isIsometry (blankLanes (I := I) (B := B) p))).congr ?_
  intro j
  ext y x
  rw [Matrix.mul_basisInclusion_apply]
  simp only [FactoryWorkspaceClock.Slot.bankColumns, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases he : i = s.site.1
  · subst i
    simp only [ite_true]
    rw [BankAllocationClock.columns_apply]
    rfl
  · simp only [he, ite_false, Matrix.mul_basisInclusion_apply]
    rfl

end

end

section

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

/-!
## All live waits during the final bank allocations
-/

section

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

/-!
## Completeness on every live idle during the final predicate program

The idle is inserted on a single wire. Inactive predicate lanes and
the copied probe register are included.
-/

section

local instance programWaitMassInst1 : Fintype TRef := inferInstance
local instance programWaitMassInst2 : Fintype In := inferInstance
local instance programWaitMassInst3 : Fintype Bank := inferInstance
local instance programWaitMassInst4 : Fintype Held := inferInstance
local instance programWaitMassInst5 : Fintype Work := inferInstance
local instance programWaitMassInst6 : DecidableEq TRef := inferInstance
local instance programWaitMassInst7 : DecidableEq In := inferInstance
local instance programWaitMassInst8 : DecidableEq Bank := inferInstance
local instance programWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance programWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryCopyInstrument (beforeCopies)
open RecoveryComplementaryProgramWait (ProgramWait factoryBranch tailBranch)
open FactoryTailChronology (CompilerIdle waitingBranch compilerDataColumns_eq)
open FactoryHeldRecordClock (FinalTick compilerProbeBranch_terminal)

local notation "Live" => PairedReplacement.Live TRef I p
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

local instance programWaitMassInst11 : Fintype Live := inferInstance
local instance programWaitMassInst12 : DecidableEq Live := inferInstance

theorem compiler_idle (C U : Set W) (s : FactoryCompilerClock.Slot p C U)
    (M : J → DitOp) (h : MatrixTP M) : MatrixTP (fun j => s.run p C U (M j)) := by
  let gs := PairedReplacement.laneSchedule p C U
  let t : AddressedLaneClock.Slot (I := I) gs p FeedbackGate.addressed :=
    ⟨⟨s.tick.lane, s.tick.gate⟩, s.lane, s.wire, s.idle⟩
  exact MatrixTP.laneIdle p FeedbackGate.addressed t h

theorem program_wait_normal (q : ProgramWait p Src Dual) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => factoryBranch (R := Unit) p α ha h₀ e q (M j)) := by
  cases q with
  | copy s =>
    exact finalCopy_normal p α ha h₀ e Src Dual _ ((MatrixTP.copyIdle p s h).raw Live)
  | compiler s =>
    exact finalBank_normal p α ha h₀ e _ (compiler_idle p Src Dual s M h)
  | data t spare i =>
    cases t with
    | copy n =>
      exact held_data p α ha h₀ e (.raw ⟨n.val + 1, by omega⟩) spare i M h
    | compiler t =>
      refine Normal.congr p (held_data p α ha h₀ e .workspace spare i M h) ?_
      intro j f
      dsimp only [factoryBranch, tailBranch, CompilerIdle.branch, waitingBranch]
      rw [compilerDataColumns_eq]
  | record t s =>
    refine Normal.congr p (held_record p α ha h₀ e s M h) ?_
    intro j f
    dsimp only [factoryBranch, tailBranch]
    rw [FinalTick.branch_transport]
  | probe t i =>
    refine Normal.congr p (held_probe p α ha h₀ e i M h) ?_
    intro j f
    dsimp only [factoryBranch, tailBranch]
    rw [compilerProbeBranch_terminal]

end

end

end

end FTQCLean.AharonovBenOr.FactoryMass

end

/-!
## The preliminary private bank, from allocation through the final lane

The raw copies and the compiler workspace start blank. The live
address of the fault determines the complete family inserted between
the fixed preparation of the head and the controlled coupling.
-/

section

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

end
