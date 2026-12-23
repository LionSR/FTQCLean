/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CutCalculus

/-!
# Lifting the preliminary compiler and the complementary tail

A completed pre-bank matrix can be arbitrary on every row, including
the rejected rows. The tail merely reindexes, allocates fresh work
and runs the same reversible conditional replacement circuit.
-/

open scoped Kronecker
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

local instance preliminaryMassInst1 : Fintype TRef := inferInstance
local instance preliminaryMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance preliminaryMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance preliminaryMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance preliminaryMassInst5 : Fintype Work := inferInstance
local instance preliminaryMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance preliminaryMassInst7 : Fintype JunkI := inferInstance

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

local instance preliminaryMassInst8 : Fintype H := inferInstance
local instance preliminaryMassInst9 : Fintype Live := inferInstance
local instance preliminaryMassInst10 : Fintype Pre := inferInstance
local instance preliminaryMassInst11 : Fintype In := inferInstance
local instance preliminaryMassInst12 : DecidableEq W := inferInstance
local instance preliminaryMassInst13 : DecidableEq Spect := inferInstance
local instance preliminaryMassInst14 : DecidableEq Live := inferInstance
local instance preliminaryMassInst15 : DecidableEq H := inferInstance
local instance preliminaryMassInst16 : DecidableEq Pre := inferInstance
local instance preliminaryMassInst17 : DecidableEq TRef := inferInstance
local instance preliminaryMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

theorem Normal.congr {A B : J → Branches} (h : Normal p A)
    (he : ∀ j f, A j f = B j f) : Normal p B :=
  (show A = B from funext (fun j => funext (he j))) ▸ h

theorem tail_normal (C D' : Set W) (M : J → Matrix Pre Unit ℂ) (h : MatrixTP M) :
    Normal p (fun j f => elementaryTail p C D' f (M j)) := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef C D'
  have hu : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work In _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  have ht : MatrixTP (fun j => (M j).submatrix (tailLayout p).symm id) :=
    reindexOutput_isTP (K := KrausFamily.mk J M) h (tailLayout p).symm
  refine ⟨_, ht.follow hu, ?_⟩
  intro j f
  simp only [elementaryTail, ElementaryReplacement.replacementBranch,
    FinalFactoryFault.projectReport, U, Matrix.mul_assoc]

theorem preliminaryCopy_tp (before after : List (I × I)) (M : J → Matrix Grid Grid ℂ)
    (h : MatrixTP M) :
    MatrixTP (fun j => beforeTailWithCopyFault (R := Unit) p α ha h₀ e before after (M j)) := by
  have hc : MatrixTP (fun j =>
      PrivateRejectionFlags.replacementColumns p Live before after (M j)) :=
    (h.copy before after).raw Live
  have hp := (hc.start (nativeHead_isometry p α ha h₀ e)).follow
    (bankProgram_isometry p (zeroLabelCode α h₀ k))
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  simp only [FactoryPreliminaryInstrument.control, bankProgram,
    beforeTailWithCopyFault, PrivateRejectionFlags.prepareCopyReplacement, Matrix.mul_assoc]

theorem preliminaryBank_tp (i : I)
    (loc : J → PredicateLocation p (zeroLabelCode α h₀ k : Set W))
    (h : MatrixTP (fun j => predicateLocationMatrix p (loc j).before (loc j).after
      (loc j).replacement)) :
    MatrixTP (fun j => predicateLocationBeforeTail (R := Unit) p α ha h₀ e i (loc j)) := by
  let C : Set W := zeroLabelCode α h₀ k
  let B := fun j => onePredicateLane p C i
    (predicateLocationMatrix p (loc j).before (loc j).after (loc j).replacement)
  have hb : MatrixTP B := h.lane i (fun _ =>
    eval ((PrivateRejectionFlags.laneSchedule p C).map FeedbackGate.addressed))
      (fun _ => eval_unitary _)
  have ht : MatrixTP (fun j => (1 : Matrix H H ℂ) ⊗ₖ B j) :=
    withLeftIdentity_isTP H (K := KrausFamily.mk J B) hb
  have hp := ht.start (beforeWorkspace_isometry p α ha h₀ e)
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  simp only [FactoryPreliminaryInstrument.control, beforeWorkspace,
    predicateLocationBeforeTail, prepareWithPredicateLane, B, C, Matrix.mul_assoc]

end

end FTQCLean.AharonovBenOr.FactoryMass
