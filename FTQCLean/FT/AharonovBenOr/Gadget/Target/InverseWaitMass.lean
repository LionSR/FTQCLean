/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HeadMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TerminalWaitMass

/-!
# Inverse-clock idles and retained payloads

The first word sees the actual prefix and suffix of the inverse
Fourier layer. A spectator commutes through the suffix, leaving a
one-port complete family on the retained tensor factor.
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

end FTQCLean.AharonovBenOr.FactoryMass
