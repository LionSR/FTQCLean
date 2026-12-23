/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TensorMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryMass

/-!
# Normalization at every physical gate of the four-word head

The two SUMs and the two weighted Fourier gates have different local
dimensions. The proof lifts the replacement on its actual input basis,
keeps all uncharged gates, then restores the original coordinate order.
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

local instance headMassInst1 : Fintype TRef := inferInstance
local instance headMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance headMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance headMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance headMassInst5 : Fintype Work := inferInstance
local instance headMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance headMassInst7 : Fintype JunkI := inferInstance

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

local instance headMassInst8 : Fintype H := inferInstance
local instance headMassInst9 : Fintype Live := inferInstance
local instance headMassInst10 : Fintype Pre := inferInstance
local instance headMassInst11 : Fintype In := inferInstance
local instance headMassInst12 : DecidableEq W := inferInstance
local instance headMassInst13 : DecidableEq Spect := inferInstance
local instance headMassInst14 : DecidableEq Live := inferInstance
local instance headMassInst15 : DecidableEq H := inferInstance
local instance headMassInst16 : DecidableEq Pre := inferInstance
local instance headMassInst17 : DecidableEq TRef := inferInstance
local instance headMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open RecoveryFaultLocations (FourierDirection)
open PreparedFactory.Schedule (HeadGate)
open FactoryGateIndex (HeadInput headFault)

local notation "Pair" => D × D
local notation "Cell" => Pair × Pair

def ForwardTP (g : HeadGate) (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) : Prop :=
  match g, M with
  | .sum12, M | .sum34, M => MatrixTP (X := Pair) (Y := Pair) M
  | .firstFourier, M | .thirdFourier, M => MatrixTP (X := D) (Y := D) M

private theorem ident_iso (X : Type) [Fintype X] [DecidableEq X] :
    (1 : Matrix X X ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]

theorem forward_cell (g : HeadGate) (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ)
    (h : ForwardTP p g M) (c : Dˣ) :
    MatrixTP (fun j => (headFault p g (M j)).cell p c) := by
  let U := weightedFourier p c ⊗ₖ (1 : Matrix D D ℂ)
  have hU : Uᴴ * U = 1 :=
    isometry_tensor (Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p c)) (ident_iso D)
  have h₁ : (sum12Cell p)ᴴ * sum12Cell p = 1 :=
    isometry_tensor (Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p)) (ident_iso Pair)
  have h₂ : (sum34Cell p)ᴴ * sum34Cell p = 1 :=
    isometry_tensor (ident_iso Pair) (Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p))
  have hr : (rotateCell p c)ᴴ * rotateCell p c = 1 := isometry_tensor hU hU
  cases g with
  | sum12 =>
    have hm : MatrixTP (X := Pair) (Y := Pair) M := h
    exact ((hm.right (ident_iso Pair)).follow h₂).follow hr
  | sum34 =>
    have hm : MatrixTP (X := Pair) (Y := Pair) M := h
    exact ((hm.left (ident_iso Pair)).start h₁).follow hr
  | firstFourier =>
    have hm : MatrixTP (X := D) (Y := D) M := h
    exact ((hm.right (ident_iso D)).right hU).start (isometry_mul h₂ h₁)
  | thirdFourier =>
    have hm : MatrixTP (X := D) (Y := D) M := h
    exact ((hm.right (ident_iso D)).left hU).start (isometry_mul h₂ h₁)

private theorem cell_unitary (c : Dˣ) :
    idealHeadCell p c ∈ Matrix.unitaryGroup Cell ℂ := by
  have h₁ := Matrix.kronecker_mem_unitary (ditSUM_unitary p)
    (one_mem (Matrix.unitaryGroup Pair ℂ))
  have h₂ := Matrix.kronecker_mem_unitary (one_mem (Matrix.unitaryGroup Pair ℂ))
    (ditSUM_unitary p)
  have hU := Matrix.kronecker_mem_unitary (weightedFourier_unitary p c)
    (one_mem (Matrix.unitaryGroup D ℂ))
  exact mul_mem (Matrix.kronecker_mem_unitary hU hU) (mul_mem h₂ h₁)

theorem forward_head_tp (i : I) (g : HeadGate)
    (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) (h : ForwardTP p g M) :
    MatrixTP (fun j => nativeHeadWithFault p Unit α ha h₀ e i (headFault p g (M j))) := by
  let w := polynomialFourierWeights p α ha h₀
  have hv := (forward_cell p g M h (w i)).update i (fun l => idealHeadCell p (w l))
    (fun l => cell_unitary p (w l))
  have hh := hv.lift (headByCoordinate (R := Unit) p) (headByCoordinate (R := Unit) p)
  refine (hh.start (attachHead_zero_isometry p α ha h₀ e)).congr ?_
  intro j
  exact (nativeHeadWithFault_coordinate (R := Unit) p α ha h₀ e i _).symm

theorem prepare_control_iso (C : Set W) (x : W) :
    (PrivateRejectionFlags.prepareAndControl p Spect C x)ᴴ *
      PrivateRejectionFlags.prepareAndControl p Spect C x = 1 := by
  rw [PrivateRejectionFlags.prepareAndControl_eq]
  exact Matrix.basisInclusion_isIsometry _

set_option maxHeartbeats 600000 in
-- The head and prepared bank carry different nested instances for the same wire layout.
theorem forward_tp (i : I) (g : HeadGate)
    (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) (h : ForwardTP p g M) :
    MatrixTP (fun j => beforeTailWithHeadFault (R := Unit) p α ha h₀ e i
      (headFault p g (M j))) := by
  have ht := (forward_head_tp p α ha h₀ e i g M h).follow
    (prepare_control_iso p (zeroLabelCode α h₀ k) 1)
  refine (ht.follow (undoFirst_isometry p
    (polynomialFourierWeights p α ha h₀))).congr ?_
  intro j
  rfl

set_option maxHeartbeats 600000 in
-- Unfolding the inverse rotation exposes the complete five-word spectator layout.
theorem inverse_tp (i : I) (M : J → Matrix D D ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => inverseGateBeforeTail (R := Unit) p α ha h₀ e i (M j)) := by
  let w := polynomialFourierWeights p α ha h₀
  let d := FourierDirection.inverse
  have hp := h.update i (fun l => d.factor (w l)) (fun l => d.factor_unitary _)
  have ht := hp.lift (focusFirst (R := Unit) p) (focusFirst (R := Unit) p)
  refine (ht.start (isometry_mul (prepare_control_iso p (zeroLabelCode α h₀ k) 1)
    (nativeHead_isometry p α ha h₀ e))).congr ?_
  intro j
  rfl

end

end FTQCLean.AharonovBenOr.FactoryMass
