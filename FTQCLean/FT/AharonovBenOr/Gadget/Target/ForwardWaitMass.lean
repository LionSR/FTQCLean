/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.InverseWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.EarlyGates
import FTQCLean.FT.AharonovBenOr.Gadget.Target.RetainedWaitMass

/-!
# A forward-clock idle yields one complete local head channel

The location of a displaced idle depends only on the lane, the wire
and the number of already executed head gates. The right or left
unitary factor is therefore shared by all Kraus labels.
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

local instance forwardWaitMassInst1 : Fintype TRef := inferInstance
local instance forwardWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance forwardWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance forwardWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance forwardWaitMassInst5 : Fintype Work := inferInstance
local instance forwardWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance forwardWaitMassInst7 : Fintype JunkI := inferInstance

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

local instance forwardWaitMassInst8 : Fintype H := inferInstance
local instance forwardWaitMassInst9 : Fintype Live := inferInstance
local instance forwardWaitMassInst10 : Fintype Pre := inferInstance
local instance forwardWaitMassInst11 : Fintype In := inferInstance
local instance forwardWaitMassInst12 : DecidableEq W := inferInstance
local instance forwardWaitMassInst13 : DecidableEq Spect := inferInstance
local instance forwardWaitMassInst14 : DecidableEq Live := inferInstance
local instance forwardWaitMassInst15 : DecidableEq H := inferInstance
local instance forwardWaitMassInst16 : DecidableEq Pre := inferInstance
local instance forwardWaitMassInst17 : DecidableEq TRef := inferInstance
local instance forwardWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)

open FactoryForwardClock (Wire resolved beforeTick)
open PreparedFactory.Schedule (HeadGate)
open FactoryGateIndex (HeadInput headFault)
open FactoryHeadCouplingCoverage (ForwardWait)
open AddressedOnsiteClock (project)

theorem resolved_complete (c : Dˣ) (n : ℕ) (s : Wire) (M : J → DitOp) (h : MatrixTP M) :
    ∃ (g : HeadGate) (T : J → Matrix (HeadInput p g) (HeadInput p g) ℂ),
      ForwardTP p g T ∧ ∀ j, resolved p c n s (M j) = headFault p g (T j) := by
  have hf := Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p c)
  have hs := Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p)
  have hl := h.untouchedLeft D
  have hr := h.untouchedRight D
  cases s with
  | first =>
    by_cases hz : n = 0
    · exact ⟨.sum12, _, hr.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    by_cases hn : n ≤ 2
    · exact ⟨.firstFourier, _, h.follow hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
    exact ⟨.firstFourier, _, h.start hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
  | second =>
    by_cases hz : n = 0
    · exact ⟨.sum12, _, hl.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    exact ⟨.sum12, _, hl.start hs, fun _ => by simp [resolved, hz, headFault]⟩
  | third =>
    by_cases hz : n ≤ 1
    · exact ⟨.sum34, _, hr.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    by_cases hn : n ≤ 3
    · exact ⟨.thirdFourier, _, h.follow hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
    exact ⟨.thirdFourier, _, h.start hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
  | fourth =>
    by_cases hz : n ≤ 1
    · exact ⟨.sum34, _, hl.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    exact ⟨.sum34, _, hl.start hs, fun _ => by simp [resolved, hz, headFault]⟩

theorem forward_wait_normal (s : ForwardWait I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (s.branch p α ha h₀ e (M j))) := by
  cases s with
  | spare u i => exact early_payload p α ha h₀ e (.headSpare u) i M h
  | addressed u =>
    let w := polynomialFourierWeights p α ha h₀
    obtain ⟨g, T, ht, he⟩ := resolved_complete p (w u.lane)
      (project u.lane (beforeTick u.tick)).length u.wire M h
    refine Normal.congr p (corrected_normal (k := k) p α h₀ _
      (forward_tp p α ha h₀ e u.lane g T ht)) ?_
    intro j f
    have hu (v : W) : u.branch (R := Unit) p α ha h₀ e (M j) v =
        elementaryTail p Src (reedSolomon α (2 * k + 1)) v
          (beforeTailWithHeadFault p α ha h₀ e u.lane (headFault p g (T j))) := by
      rw [FactoryForwardClock.Slot.branch, u.head_eq (R := Unit) p α ha h₀ e, he j]
      rfl
    change _ = corrected (R := Unit) (k := k) p α h₀ (u.branch p α ha h₀ e (M j)) f
    rw [funext hu]

end

end FTQCLean.AharonovBenOr.FactoryMass
