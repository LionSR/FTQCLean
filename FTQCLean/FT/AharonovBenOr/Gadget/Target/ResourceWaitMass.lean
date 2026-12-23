/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.InverseWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.SeedMass

/-!
# Resource preparation with an arbitrary live-wire idle channel

Install the channel on the live prefix at its actual cut. Passing
through blank extension does not move the fault to another word.
The selected block and the cut are common to all environment labels.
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

local instance resourceWaitMassInst1 : Fintype TRef := inferInstance
local instance resourceWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance resourceWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance resourceWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance resourceWaitMassInst5 : Fintype Work := inferInstance
local instance resourceWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance resourceWaitMassInst7 : Fintype JunkI := inferInstance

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

local instance resourceWaitMassInst8 : Fintype H := inferInstance
local instance resourceWaitMassInst9 : Fintype Live := inferInstance
local instance resourceWaitMassInst10 : Fintype Pre := inferInstance
local instance resourceWaitMassInst11 : Fintype In := inferInstance
local instance resourceWaitMassInst12 : DecidableEq W := inferInstance
local instance resourceWaitMassInst13 : DecidableEq Spect := inferInstance
local instance resourceWaitMassInst14 : DecidableEq Live := inferInstance
local instance resourceWaitMassInst15 : DecidableEq H := inferInstance
local instance resourceWaitMassInst16 : DecidableEq Pre := inferInstance
local instance resourceWaitMassInst17 : DecidableEq TRef := inferInstance
local instance resourceWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)

open FactoryResourceClock (Cut seedSites singleHead)
open FactoryResourceInstrument (ketWeight attachResource resourceInput_eq)
open ZeroLabelEncoder (schedule encode)
open AddressedOnsiteClock (run)

theorem seed_run_unitary (sites : List I) :
    run (fun _ : I => weightedFourier p 1) sites ∈ Matrix.unitaryGroup W ℂ := by
  induction sites with
  | nil => exact one_mem _
  | cons i sites ih =>
    rw [run, ManyBody.placeAt_eq_piKronecker]
    apply mul_mem ih
    apply Matrix.piKronecker_mem_unitaryGroup
    intro l
    by_cases h : l = i
    · subst l
      rw [Function.update_self]
      exact weightedFourier_unitary p 1
    rw [Function.update_of_ne h]
    exact one_mem _

theorem wait_weight_aux (U V : Matrix W W ℂ)
    (hu : U ∈ Matrix.unitaryGroup W ℂ) (hv : V ∈ Matrix.unitaryGroup W ℂ)
    (i : I) (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y =>
      (U * ManyBody.placeAt (X := fun _ : I => D) i (M j) *
        Matrix.of (fun x (_ : Unit) => V x 0)) y ()) = 1 := by
  have ht := ((h.put i).follow (Matrix.mem_unitaryGroup_iff'.mp hu)).start
    (Matrix.mem_unitaryGroup_iff'.mp hv)
  refine weight_from_matrix p _ ht _ ?_
  intro j x
  rfl

theorem seed_cut_weight {gs : List (FeedbackGate I p)} (n : Fin ((seedSites e).length + 1))
    (i : I) (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y =>
      (Cut.seed (p := p) (e := e) (gs := gs) n).waitColumn p i trivial (M j) y ()) = 1 :=
  wait_weight_aux p _ _ (mul_mem (eval_unitary (gs.map FeedbackGate.addressed))
    (seed_run_unitary p ((seedSites e).drop n.val)))
    (seed_run_unitary p ((seedSites e).take n.val)) i M h

theorem wait_weight {gs : List (FeedbackGate I p)} (c : Cut p e gs) (i : I) (hi : c.Live p i)
    (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y => c.waitColumn p i hi (M j) y ()) = 1 := by
  cases c with
  | allocate n =>
    refine Eq.trans ?_ (seed_cut_weight p e (gs := gs) 0 i M h)
    refine sum_congr rfl fun j _ => ?_
    rw [Cut.allocate_wait_eq p n i hi (M j)]
  | seed n => exact seed_cut_weight p e (gs := gs) n i M h
  | fill n =>
    exact wait_weight_aux p _ _ (eval_unitary ((gs.drop n.val).map FeedbackGate.addressed))
      (mul_mem (eval_unitary ((gs.take n.val).map FeedbackGate.addressed))
        (FifthPreparation.seedFourier p e).op_mem_unitaryGroup) i M h

theorem single_head_mass (n : Fin 5) (a : J → W → ℂ) (h : ∑ j, ketWeight p (a j) = 1) :
    MatrixTP (fun j => beforeTail p α ha h₀ k
      (singleHead (R := Unit) p α ha h₀ e (a j) n)) := by
  let b := FactoryInitialization.blockResource n
  refine (resource_tp p α ha h₀ e b a h).congr ?_
  intro j
  rw [resourceInput_eq]
  dsimp only [b]
  fin_cases n <;> rfl

theorem resource_wait_normal (z : FactoryResourceCoverage.Wait p α ha h₀ e)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (z.branch p α ha h₀ e (M j))) := by
  obtain ⟨n, c, i, hi, hz⟩ := z.single_cut (R := Unit) p α ha h₀ e
  have ht := single_head_mass p α ha h₀ e n _ (wait_weight p e c i hi M h)
  refine Normal.congr p (corrected_normal (k := k) p α h₀ _ ht) ?_
  intro j f
  rw [funext (hz (M j))]
  rfl

end

end FTQCLean.AharonovBenOr.FactoryMass
