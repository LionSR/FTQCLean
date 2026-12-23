/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.LaneWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HeldWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ProgramMass

/-!
# Completeness on every live idle during the final predicate program

The idle is inserted on a single wire. Inactive predicate lanes and
the copied probe register are included.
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

end FTQCLean.AharonovBenOr.FactoryMass
