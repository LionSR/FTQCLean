/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetFourier
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetSource
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetCharges

/-!
# Every clean two-stage work slice resets arbitrary input

This is a property of the concrete extraction, report, correction,
controlled reserve and uncomputation matrices. There is no assumption
on the received vector and no postselection on the syndrome.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

open AddressedFaultSupport RecoveryLaneFault

local notation "Env" => OtherPorts I p
local instance ccbranchInst1 : Fintype Env := inferInstance

variable {w : Waits I p} {j : Bool} {m : RecoveryMasks I}
  (d : DrawFront (f.schedule w j) m)
  (x z : I → Source I p) (rx rz : Source I p)

def Spare (r : Source I p) (L : LinearCode (ZMod p) I) : Prop :=
  ∀ a, ∃ c : ℂ, r.ket a = c • syndromeTarget L.toAddSubgroup

theorem dit_inside (hx : Quality x C ∅) (hr : Spare rx (zeroLabelCode f.points f.nz f.degree))
    (a : (d.suppliedDit x rx).Index)
    (h : appendCharge (d.physical.ditExtract (∅, ()) a.1.1.1)
      (d.physical.ditTail (∅, ()) a.1.2.1) = 0)
    (v : W → ℂ) : Inside C ((d.suppliedDit x rx).op a *ᵥ v) := by
  let H := d.physical.ditExtract (∅, ()) a.1.1.1
  let T := d.physical.ditTail (∅, ()) a.1.2.1
  obtain ⟨c, hc⟩ := clean_source H T h a.2 rx a.1.2.2 x hx a.1.1.2
  rw [show (d.suppliedDit x rx).op a *ᵥ v = _ from hc v]
  refine inside_smul _ (half_inside _ _ _ _ _ _ ?_) c
  intro y hy
  exact zeroLabelCode_le f.points f.nz f.degree (stock_inside _ _ (hr _) y hy)

theorem phase_in_code (hz : Quality z D ∅) (hr : Spare rz B) (i : d.X × d.T)
    (a : (d.suppliedPhase z rz i).Index)
    (h : appendCharge (d.physical.phaseExtract (∅, ()) i a.1.1.1)
      (d.physical.phaseTail (∅, ()) i a.1.2.1) = 0) (v : W → ℂ) (hv : Invariant B v) :
    Inside D ((d.suppliedPhase z rz i).op a *ᵥ v) ∧
      Invariant B ((d.suppliedPhase z rz i).op a *ᵥ v) := by
  let H := d.physical.phaseExtract (∅, ()) i a.1.1.1
  let T := d.physical.phaseTail (∅, ()) i a.1.2.1
  obtain ⟨c, hc⟩ := clean_source H T h a.2 rz a.1.2.2 z hz a.1.1.2
  rw [show (d.suppliedPhase z rz i).op a *ᵥ v = _ from hc v]
  have hb : B ≤ D := zeroLabelCode_le f.points f.nz (2 * f.degree)
  constructor
  · refine inside_smul _ (half_inside _ _ _ _ _ _ ?_) c
    intro y hy
    exact hb (stock_inside _ _ (hr _) y hy)
  exact invariant_smul _ (half_invariant _ _ _ hb _ _ _ (stock_invariant _ _ (hr _)) hv) c

theorem reset_supplied (h : d.Clean) (hx : Quality x C ∅) (hz : Quality z D ∅)
    (hrx : Spare rx (zeroLabelCode f.points f.nz f.degree)) (hrz : Spare rz B)
    (a : (d.supplied x z rx rz f.weights).Index) :
    f.Resets ((d.supplied x z rx rz f.weights).op a) := by
  let i := d.stage x rx a.1
  let l : d.Z × d.V := (a.2.1.1.1, a.2.1.2.1)
  obtain ⟨h₁, h₂⟩ := h i l
  apply f.resets_of_columns
  intro v
  let X := (d.suppliedDit x rx).op a.1
  let Z := (d.suppliedPhase z rz i).op a.2
  have hxv := f.dit_inside d x rx hx hrx a.1 h₁ v
  have hzv := f.phase_in_code d z rz hz hrz i a.2 h₂ _ (f.forward_invariant _ hxv)
  change ∃ a, ((U).adjoint.op * Z * (U).op * X) *ᵥ v = f.encodeWord *ᵥ a
  simp only [← Matrix.mulVec_mulVec]
  exact f.inverse_encoded _ hzv.1 hzv.2

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
