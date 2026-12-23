/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.InverseWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.LaneWaitMass

/-!
# A single complete idle before, within or after the coupling grid

The cut uses the literal word ordering of the compiler, including
waits on the active lane outside the gate's ports. The coupling
registers are then returned to the five-word layout.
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
