/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TensorMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PreliminaryMass

/-!
# Normalization of the four physical steps in the conditional coupling

Separate the active cell in the actual `evalLayer` product. The other
cells remain unitary. Insert the local replacement between the exact
addressed prefix and suffix before placing the resulting cell.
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

local instance couplingMassInst1 : Fintype TRef := inferInstance
local instance couplingMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance couplingMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance couplingMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance couplingMassInst5 : Fintype Work := inferInstance
local instance couplingMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance couplingMassInst7 : Fintype JunkI := inferInstance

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
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance couplingMassInst8 : Fintype H := inferInstance
local instance couplingMassInst9 : Fintype Live := inferInstance
local instance couplingMassInst10 : Fintype Pre := inferInstance
local instance couplingMassInst11 : Fintype In := inferInstance
local instance couplingMassInst12 : DecidableEq W := inferInstance
local instance couplingMassInst13 : DecidableEq Spect := inferInstance
local instance couplingMassInst14 : DecidableEq Live := inferInstance
local instance couplingMassInst15 : DecidableEq H := inferInstance
local instance couplingMassInst16 : DecidableEq Pre := inferInstance
local instance couplingMassInst17 : DecidableEq TRef := inferInstance
local instance couplingMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FlaggedCoupling (geometry System Grid Port cellMatrix CellMatrix evalLayer replaceAt)
open ElementaryCoupling (CellFault LocalMatrix)
open ElementarySwap (GateSpec)

local notation "Sys" => System I p
local notation "Wire" => (W × W) × W

private def remaining (l : List I) : Matrix (Grid I p) (Grid I p) ℂ :=
  (l.map fun i => ManyBody.place (X := Sys) ((geometry I).cell i)
    (cellMatrix p i 1)).prod

private theorem remaining_unitary (l : List I) :
    remaining p l ∈ Matrix.unitaryGroup (Grid I p) ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih =>
    change ManyBody.place (X := Sys) ((geometry I).cell i) (cellMatrix p i 1) *
      remaining p l ∈ _
    exact mul_mem (ManyBody.place_mem_unitaryGroup
      (Qudit.permMatrix_mem_unitaryGroup _)) ih

private theorem layer_cut (i : I) (M : CellMatrix p i) :
    evalLayer p (replaceAt p (fun j => cellMatrix p j 1) i M) =
      ManyBody.place (X := Sys) ((geometry I).cell i) M *
        remaining p ((univ : Finset I).erase i).toList := by
  let l := ((univ : Finset I).erase i).toList
  have hn : i ∉ l := by simp [l]
  have hall (j : I) : j ∈ i :: l := by by_cases h : j = i <;> simp [h, l]
  rw [FlaggedCoupling.evalLayer_prod p _ (i :: l)
    (List.nodup_cons.mpr ⟨hn, nodup_toList _⟩) hall, List.map_cons, List.prod_cons]
  have he : replaceAt p (fun j => cellMatrix p j 1) i M i = M := by simp [replaceAt]
  rw [he]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left ?_))
  intro j hj
  have hij : i ≠ j := fun e => hn (e ▸ hj)
  simp [replaceAt, hij]

theorem layer_tp (i : I) (M : J → CellMatrix p i) (h : MatrixTP M) :
    MatrixTP (fun j => evalLayer p (replaceAt p (fun l => cellMatrix p l 1) i (M j))) := by
  have hp := h.region ((geometry I).cell i)
  refine (hp.start (Matrix.mem_unitaryGroup_iff'.mp
    (remaining_unitary p ((univ : Finset I).erase i).toList))).congr ?_
  exact fun j => (layer_cut p i (M j)).symm

theorem coupling_tp (i : I) (M : J → CellMatrix p i) (h : MatrixTP M) :
    MatrixTP (fun j => couplingCellBeforeTail (R := Unit) p α ha h₀ e i (M j)) := by
  have hl := layer_tp p i M h
  have hgrid : MatrixTP (fun j => nativeControlWithCell (R := Unit) p 1 i (M j)) := by
    unfold nativeControlWithCell couplingOp
    exact (hl.layout _ _).lift (couplingRegisters p) (couplingRegisters p)
  have hc : (PrivateRejectionFlags.prepare (I := I) p Live (zeroLabelCode α h₀ k))ᴴ *
      PrivateRejectionFlags.prepare (I := I) p Live (zeroLabelCode α h₀ k) = 1 := by
    rw [PrivateRejectionFlags.prepare_eq]
    exact Matrix.basisInclusion_isIsometry _
  exact (hgrid.start (isometry_mul hc (nativeHead_isometry p α ha h₀ e))).follow
    (undoFirst_isometry p (polynomialFourierWeights p α ha h₀))

theorem elementary_tp (i : I) (d : J → CellFault p)
    (u v : List (GateSpec Port p)) (hu : ∀ j, (d j).before = u) (hv : ∀ j, (d j).after = v)
    (h : MatrixTP (fun j => (d j).replacement)) :
    MatrixTP (fun j => elementaryGateBeforeTail (R := Unit) p α ha h₀ e i (d j)) := by
  have hs := h.follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (v.map (GateSpec.addressed p))))
  have ht := hs.start (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (u.map (GateSpec.addressed p))))
  have hm : MatrixTP (fun j => (d j).cellMatrix p i) := by
    refine (ht.layout (FlaggedCoupling.cellBasis p i) (FlaggedCoupling.cellBasis p i)).congr ?_
    intro j
    rw [ElementaryCoupling.CellFault.cellMatrix_eq, hu, hv]
    rfl
  refine (coupling_tp p α ha h₀ e i _ hm).congr ?_
  exact fun j => (elementaryGateBeforeTail_eq p α ha h₀ e i (d j)).symm

end

end FTQCLean.AharonovBenOr.FactoryMass
