/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TensorMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryMass

/-!
# Local completeness of the five native polynomial resources

A physical seed Fourier or fill gate is replaced before the five
words are assembled. Its full matrix acts on the original ports.
The proof computes the joint norm before any acceptance decision.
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

local instance seedMassInst1 : Fintype TRef := inferInstance
local instance seedMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance seedMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance seedMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance seedMassInst5 : Fintype Work := inferInstance
local instance seedMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance seedMassInst7 : Fintype JunkI := inferInstance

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

local instance seedMassInst8 : Fintype H := inferInstance
local instance seedMassInst9 : Fintype Live := inferInstance
local instance seedMassInst10 : Fintype Pre := inferInstance
local instance seedMassInst11 : Fintype In := inferInstance
local instance seedMassInst12 : DecidableEq W := inferInstance
local instance seedMassInst13 : DecidableEq Spect := inferInstance
local instance seedMassInst14 : DecidableEq Live := inferInstance
local instance seedMassInst15 : DecidableEq H := inferInstance
local instance seedMassInst16 : DecidableEq Pre := inferInstance
local instance seedMassInst17 : DecidableEq TRef := inferInstance
local instance seedMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryResourceInstrument (ketWeight attachResource attachResource_gram
  resourceInput_eq beforeControl beforeControl_isometry control_beforeControl)
open RecoveryComplementaryEarly (resourceInput)

theorem weight_from_matrix (M : J → Matrix W W ℂ) (h : MatrixTP M)
    (a : J → W → ℂ) (he : ∀ j x, M j x 0 = a j x) :
    ∑ j, ketWeight p (a j) = 1 := by
  have hc := congrArg (fun N : Matrix W W ℂ => N 0 0)
    (show ∑ j, (M j)ᴴ * M j = 1 from h)
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, he, ketWeight] using hc

open scoped Classical in
theorem seed_weight (i : Fin k) (M : J → Matrix D D ℂ) (h : MatrixTP M) :
    ∑ j, ketWeight p (seedReplacementLinear p α ha h₀ e i (M j)) = 1 := by
  let U := fun l => if l ∈ Set.range e then weightedFourier p 1 else (1 : Matrix D D ℂ)
  have hu : ∀ l, U l ∈ Matrix.unitaryGroup D ℂ := by
    intro l
    dsimp only [U]
    split
    · exact weightedFourier_unitary p 1
    exact one_mem _
  let gs := (ZeroLabelEncoder.schedule e
    (ZeroLabelEncoder.encode α ha h₀ e)).map FeedbackGate.addressed
  have hc := (h.lane (e i) U hu).follow (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary gs))
  refine weight_from_matrix p _ hc _ ?_
  intro j x
  change _ = (eval gs *ᵥ seedReplacementColumn p e i (M j)) x
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun y _ =>
    congrArg (eval gs x y * ·) (seedReplacementColumn_eq p e i (M j) y).symm

theorem fill_weight (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (M : J → Matrix (Ports p g.ports) (Ports p g.ports) ℂ) (h : MatrixTP M) :
    ∑ j, ketWeight p (fillReplacementLinear p e before after g (M j)) = 1 := by
  let U := (FifthPreparation.seedFourier p e).op
  let V := eval (before.map FeedbackGate.addressed)
  let T := eval (after.map FeedbackGate.addressed)
  have hu : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (FifthPreparation.seedFourier p e).op_mem_unitaryGroup
  have hv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have ht : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hc := ((h.ports g.ports).start (isometry_mul hv hu)).follow ht
  refine weight_from_matrix p _ hc _ ?_
  intro j x
  let B : Matrix W W ℂ := Matrix.placeOn (X := fun _ : I => D) g.ports (M j)
  change (T * (B * (V * U)) : Matrix W W ℂ) x 0 =
    (T *ᵥ (B *ᵥ (V *ᵥ (fun y => U y 0)))) x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rfl

theorem resource_tp (b : SourceResource ⊕ ProbeResource) (a : J → W → ℂ)
    (h : ∑ j, ketWeight p (a j) = 1) :
    MatrixTP (fun j => resourceInput (R := Unit) p α ha h₀ e b (a j)) := by
  have hc : MatrixTP (fun j => attachResource (R := Unit) p α ha h₀ e b (a j)) := by
    change ∑ j, (attachResource (R := Unit) p α ha h₀ e b (a j))ᴴ *
      attachResource p α ha h₀ e b (a j) = 1
    simp only [attachResource_gram, ← Finset.sum_smul, h, one_smul]
  have hp := hc.follow (beforeControl_isometry p α ha h₀ k)
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  exact (control_beforeControl p α ha h₀ k _).trans (resourceInput_eq p α ha h₀ e b _).symm

theorem preparation_tp (b : SourceResource ⊕ ProbeResource)
    (l : NativePreparationLocation p α ha h₀ e)
    (M : J → Matrix (l.Local p) (l.Local p) ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => resourceInput (R := Unit) p α ha h₀ e b
      (locatedPreparation p α ha h₀ e l (M j))) := by
  apply resource_tp p α ha h₀ e b
  cases l with
  | seed i => exact seed_weight p α ha h₀ e i M h
  | fill u v g _ => exact fill_weight p e u v g M h

end

end FTQCLean.AharonovBenOr.FactoryMass
