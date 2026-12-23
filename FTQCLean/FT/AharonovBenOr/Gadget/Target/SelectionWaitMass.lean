/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TerminalWaitMass

/-!
# All waits during the conditional-selection phase

An idle during scratch allocation acts on the actual live subset.
The proven completion identity for that subset moves it onto the
grid once. A held probe, workspace or earlier record remains a
spectator of the later operations, including the flag projection.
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
