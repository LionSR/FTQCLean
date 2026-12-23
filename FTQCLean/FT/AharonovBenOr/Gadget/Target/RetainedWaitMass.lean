/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.InverseWaitMass

/-!
# Shared early- and inverse-lifetime channels

A retained record, a second-word wire or a spare wire may already
be idle many ticks before the inverse layer starts. The exact branch
transport identifies its channel with the same physical payload at
the entry to that layer.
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

end FTQCLean.AharonovBenOr.FactoryMass
