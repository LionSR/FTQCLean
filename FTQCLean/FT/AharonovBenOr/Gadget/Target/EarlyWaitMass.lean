/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ResourceWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ForwardWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CouplingWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryWaitMass

/-!
# Channel completeness through the shared early prefix

The prefix occurrence proves that a private operation belongs to the
preliminary bank. A retained delay and an operating-lane idle have
different physical payloads and use their respective transport laws.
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

local instance earlyWaitMassInst1 : Fintype TRef := inferInstance
local instance earlyWaitMassInst2 : Fintype In := inferInstance
local instance earlyWaitMassInst3 : Fintype Bank := inferInstance
local instance earlyWaitMassInst4 : Fintype Held := inferInstance
local instance earlyWaitMassInst5 : Fintype Work := inferInstance
local instance earlyWaitMassInst6 : DecidableEq TRef := inferInstance
local instance earlyWaitMassInst7 : DecidableEq In := inferInstance
local instance earlyWaitMassInst8 : DecidableEq Bank := inferInstance
local instance earlyWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance earlyWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)


open FactoryWireClock (phase operation)
open FactoryWireCoverage (NativeWait)
open FactoryInitialization (Initializer)
open RecoveryComplementaryClock (earlyLabel corrected EarlyOccurrence originalSlice
  early_operation_label)

theorem private_birth_normal
    (z : FactoryPrivateBankClock.Wait p I ⊕ FactoryPrivateBankClock.HeldWait p I)
    (h : earlyLabel p (operation p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e
      (z.elim (FactoryPrivateBankClock.Wait.tick p) (FactoryPrivateBankClock.HeldWait.tick p)))) =
      true) (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((NativeWait.privateAllocation z : NativeWait p α ha h₀ e).branch p (M j))) := by
  rw [FactoryPrivateWireCoverage.operation_occurrence] at h
  rcases z with z | z
  · cases z with
    | preliminaryCopy s => exact pre_allocated_copy p α ha h₀ e s M hm
    | preliminaryWorkspace s => exact pre_allocated_work p α ha h₀ e s M hm
    | finalCopy s | finalWorkspace s =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.Wait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
  · cases z with
    | preData u z i => exact coupling_held_normal p α ha h₀ e (u.cut p) z i M hm
    | preOther u z i => exact early_payload p α ha h₀ e (.preliminary (u.cut p) z) i M hm
    | preFourth u i =>
      exact early_record p α ha h₀ e _ (.fourth i) M hm fun j =>
        FactoryHeldRecordClock.preliminaryAllocationBranch_terminal p α ha h₀ e u i (M j)
    | finalData u _ _ | finalRecord u _ =>
      cases u <;> simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
    | finalProbe u i =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h

theorem private_run_normal
    (z : FactoryPrivateGateCoverage.Wait p (zeroLabelCode α h₀ k : Set W)
      (reedSolomon α (2 * k + 1) : Set W))
    (h : earlyLabel p (operation p (FactoryPrivateGateCoverage.occurrence p α ha h₀ e
      (z.tick p))) = true) (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (z.branch p α ha h₀ e (M j))) := by
  rw [FactoryPrivateGateCoverage.operation_occurrence] at h
  cases z with
  | preCopy s => exact preliminary_wait_normal p α ha h₀ e (.copy s) M hm
  | preCompiler s => exact preliminary_wait_normal p α ha h₀ e (.compiler s) M hm
  | preData u z i => exact coupling_held_normal p α ha h₀ e (u.heldCut p) z i M hm
  | preOther u z i => exact early_payload p α ha h₀ e (.preliminary (u.heldCut p) z) i M hm
  | preFourth u i =>
    exact early_record p α ha h₀ e _ (.fourth i) M hm fun j =>
      FactoryHeldRecordClock.preliminaryBranch_terminal p α ha h₀ e u i (M j)
  | finalCopy s | finalCompiler s | finalProbe s _ =>
    simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h
  | finalData u _ _ | finalRecord u _ =>
    cases u <;> simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h

theorem early_wait_normal (q : EarlyOccurrence p α ha h₀ e)
    (z : NativeWait p α ha h₀ e) (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q)
    (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ (z.branch p (M j))) := by
  have h := early_operation_label p α ha h₀ e q
  rw [← hz] at h
  cases z with
  | resource s => exact resource_wait_normal p α ha h₀ e s M hm
  | forward s => exact forward_wait_normal p α ha h₀ e s M hm
  | privateAllocation s => exact private_birth_normal p α ha h₀ e s h M hm
  | privateProgram s => exact private_run_normal p α ha h₀ e s h M hm
  | coupling s =>
    cases s with
    | addressed u => exact coupling_wait_normal p α ha h₀ e (.idle u) M hm
    | held u z i => exact early_payload p α ha h₀ e (.coupling u z) i M hm
    | record u z =>
      exact early_record p α ha h₀ e _ (z.record p) M hm fun j =>
        FactoryCouplingRecordClock.branch_terminal p α ha h₀ e u z (M j)
  | inverse _ s _ => exact inverse_wait_normal p α ha h₀ e s M hm
  | scratch s =>
    rw [NativeWait.occurrence, FactorySelectionCoverage.scratch_operation] at h
    simp [earlyLabel, phase] at h
  | selection s =>
    rw [NativeWait.occurrence, FactorySelectionCoverage.selection_operation] at h
    simp [earlyLabel, phase] at h
  | terminal s =>
    change earlyLabel p (operation p
      (FactoryWireCoverage.terminalOccurrence p α ha h₀ e (s.tick p))) = true at h
    rw [FactoryWireCoverage.terminalOccurrence_operation] at h
    have hfalse (v : FactoryTerminalClock.Tick I) : earlyLabel p (v.step p) = false := by
      cases v <;> rfl
    rw [hfalse] at h
    contradiction

end

end FTQCLean.AharonovBenOr.FactoryMass
