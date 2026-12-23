/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.EarlyBirthMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HeadMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CouplingMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.SeedMass

/-!
# Completeness for the early part of the complementary schedule

The operation label determines which exact family of local matrices
must be complete. Recompilation changes the dual code in the later
bank and retains the earlier gate at its physical list position.
-/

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

local instance earlyGatesInst1 : Fintype TRef := inferInstance
local instance earlyGatesInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance earlyGatesInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance earlyGatesInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance earlyGatesInst5 : Fintype Work := inferInstance
local instance earlyGatesInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance earlyGatesInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

open FactoryGateIndex (Tick GateReplacement index_split)
open FactoryResourceCoverage (BlockTick Fill)
open ElementaryReplacement (coordinates)
open AddressedFaultSupport (eval_unitary)

omit [Nonempty I] in
def GateTP (g : Tick p α ha h₀ e) (M : J → GateReplacement p g) : Prop := by
  cases g with
  | seed _ _ | inverse _ => exact MatrixTP (X := D) (Y := D) M
  | fill _ i =>
    let gs := Fill p α ha h₀ e
    let l : NativePreparationLocation p α ha h₀ e :=
      .fill (gs.take i.val) (gs.drop (i.val + 1)) gs[i.val] (index_split gs i)
    exact MatrixTP (X := l.Local p) (Y := l.Local p) M
  | forward i =>
    exact ForwardTP p (FactoryForwardClock.schedule I)[i.val].2 M
  | privateProgram i =>
    rcases i with (i | i) | (i | i) <;> exact MatrixTP (fun j => (M j).val)
  | coupling _ | selection _ => exact MatrixTP (fun j => (M j).val)

theorem one_block_normal (b : BlockTick) (l : NativePreparationLocation p α ha h₀ e)
    (M : J → Matrix (l.Local p) (l.Local p) ℂ) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((FactoryGateIndex.inResource p b l (M j)).branch p)) := by
  let r := FactoryInitialization.blockResource (coordinates (Fin 5))[b.val]
  refine recompile_normal p α ha h₀ e (fun j => FactoryGateIndex.inResource p b l (M j))
    (fun j => .preparation r l (M j)) ?_ (preparation_tp p α ha h₀ e r l M h)
  intro j
  dsimp only [r, FactoryGateIndex.inResource]
  cases FactoryInitialization.blockResource (coordinates (Fin 5))[b.val] <;> rfl

set_option maxHeartbeats 1000000 in
-- Each branch instantiates a dependent matrix family on a different physical port type.
theorem gate_normal (g : Tick p α ha h₀ e) (hl : earlyLabel p (g.step p) = true)
    (M : J → GateReplacement p g) (h : GateTP p α ha h₀ e g M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((g.fault p (M j)).branch p)) := by
  cases g with
  | seed b i =>
    exact one_block_normal p α ha h₀ e b (.seed (FactoryGateIndex.seedIndex i)) M h
  | fill b i =>
    let gs := Fill p α ha h₀ e
    exact one_block_normal p α ha h₀ e b (.fill (gs.take i.val)
      (gs.drop (i.val + 1)) gs[i.val] (index_split gs i)) M h
  | forward i =>
    let q := (FactoryForwardClock.schedule I)[i.val]
    exact recompile_normal p α ha h₀ e (fun j => (Tick.forward i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .forward q.1 (FactoryGateIndex.headFault p q.2 (M j))) (fun _ => rfl)
      (forward_tp p α ha h₀ e q.1 q.2 M h)
  | inverse i =>
    exact recompile_normal p α ha h₀ e (fun j => (Tick.inverse i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .late (.inverseRotation (coordinates I)[i.val] (M j))) (fun _ => rfl)
      (inverse_tp p α ha h₀ e (coordinates I)[i.val] M h)
  | coupling i =>
    let gs := ElementaryCoupling.cellSteps p
    let d := fun j => (⟨gs.take i.gate.val, i.activeGate _, gs.drop (i.gate.val + 1),
      index_split gs i.gate, (M j).val, (M j).property⟩ : ElementaryCoupling.CellFault p)
    exact recompile_normal p α ha h₀ e (fun j => (Tick.coupling i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .late (.couplingGate (i.activeLane _) (d j))) (fun _ => rfl)
      (elementary_tp p α ha h₀ e (i.activeLane _) d (gs.take i.gate.val) (gs.drop (i.gate.val + 1))
        (fun _ => rfl) (fun _ => rfl) h)
  | selection i => simp [earlyLabel, Tick.step, phase] at hl
  | privateProgram i =>
    rcases i with (i | i) | (i | i)
    · let vs := PrivateRejectionFlags.visits I
      let g : Tick p α ha h₀ e := .privateProgram (.inl (.copy i))
      exact recompile_normal p α ha h₀ e (fun j => g.fault p (M j))
        (fun j => .preliminaryCopy ⟨vs.take i.val, vs[i.val], vs.drop (i.val + 1),
          index_split vs i, (M j).val, (M j).property⟩) (fun _ => rfl)
        (preliminaryCopy_tp p α ha h₀ e (vs.take i.val) (vs.drop (i.val + 1))
          (fun j => (M j).val) h)
    · let C : Set W := zeroLabelCode α h₀ k
      let gs := PrivateRejectionFlags.laneSchedule p C
      let g : Tick p α ha h₀ e := .privateProgram (.inl (.compiler i))
      let d := fun j => (⟨gs.take i.gate.val, i.activeGate p gs, gs.drop (i.gate.val + 1),
        index_split gs i.gate, (M j).val, (M j).property⟩ : PredicateLocation p C)
      have hm : MatrixTP (fun j => (M j).val) := h
      have hh := hm.follow (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
        ((gs.drop (i.gate.val + 1)).map FeedbackGate.addressed)))
      have ht := hh.start (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
        ((gs.take i.gate.val).map FeedbackGate.addressed)))
      exact recompile_normal p α ha h₀ e (fun j => g.fault p (M j))
        (fun j => .preliminaryPredicate (i.activeLane p gs) (d j)) (fun _ => rfl)
        (preliminaryBank_tp p α ha h₀ e (i.activeLane p gs) d ht)
    · simp [earlyLabel, Tick.step, FactoryPrivateGateCoverage.Tick.label, phase] at hl
    · simp [earlyLabel, Tick.step, FactoryPrivateGateCoverage.Tick.label, phase] at hl

end

end FTQCLean.AharonovBenOr.FactoryMass
