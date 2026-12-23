/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TerminalWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryMass

/-!
# Channels on live data, reference records and probes in the final bank

Transport each local operation either to the actual paired input or
to a retained output wire. No assumption on the flag values is used.
-/

open scoped Kronecker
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

end FTQCLean.AharonovBenOr.FactoryMass
