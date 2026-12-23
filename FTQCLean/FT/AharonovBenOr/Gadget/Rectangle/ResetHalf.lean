/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetColumns

/-!
# Support and translation invariance after an arbitrary clean half

Separate the two branches of the physical controlled swap on each
fixed work slice. On acceptance the residual belongs to the code
by construction of the coset leader. On rejection the reserved
word supplies the output. Neither argument uses a correctable radius.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.NativeReset

open AddressedFaultSupport FeedbackGate JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations RecoveryLaneFault CompiledRecoveryAttachment
open RepeatedExtraction (wordBasis extractionSchedule extraction_complete)
open CleanNativeReserve CleanReserveOutput

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Cpy" => Matrix W W ℂ

local instance ccrangeInst1 : DecidableEq Env := inferInstance
local instance ccrangeInst2 : Fintype Env := inferInstance
local instance ccrangeCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

def accepted (k : Env) (u v : W → ℂ) (y x : W) (t : I → C) : ℂ :=
  if q < hammingNorm (correctionLeader C x) then 0 else
    ∑ b, if y = x - correctionLeader C x ∧ k = garbage C q b (copies C x t)
      then u b * (targetAmplitude C * v x) else 0

def rejected (k : Env) (u v : W → ℂ) (y x : W) (t : I → C) : ℂ :=
  if q < hammingNorm (correctionLeader C x) ∧ k = garbage C q x (copies C x t)
    then u y * (targetAmplitude C * v x) else 0

theorem half_split (k : Env) (u v : W → ℂ) (y : W) :
    half s C q k u v y =
      (∑ x, ∑ t : I → C, accepted C q k u v y x t) +
      (∑ x, ∑ t : I → C, rejected C q k u v y x t) := by
  rw [half_entry, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : q < hammingNorm (correctionLeader C x)
  · by_cases hk : k = garbage C q x (copies C x t) <;>
      simp [accepted, rejected, redirect, h, hk]
  · simp [accepted, rejected, redirect, h]

def Inside (u : W → ℂ) : Prop := ∀ y, u y ≠ 0 → y ∈ C

def Invariant (u : W → ℂ) : Prop := ∀ x z, z ∈ C → u (x + z) = u x

theorem half_inside (k : Env) (u v : W → ℂ) (hu : Inside C u) :
    Inside C (half s C q k u v) := by
  intro y h
  by_contra hy
  have ha (x : W) : y ≠ x - correctionLeader C x := by
    rintro rfl
    exact hy (correctionLeader_same_coset C x)
  have hz : u y = 0 := Classical.byContradiction fun hn => hy (hu y hn)
  apply h
  simp [half_split, accepted, rejected, ha, hz]

variable {B : LinearCode (ZMod p) I}

theorem accepted_shift (hBC : B ≤ C) (k : Env) (u v : W → ℂ) (hv : Invariant B v)
    (y x z : W) (hz : z ∈ B) (t : I → C) :
    accepted C q k u v (y + z) (x + z) (t - fun _ => ⟨z, hBC hz⟩) =
      accepted C q k u v y x t := by
  have hc : correctionLeader C (x + z) = correctionLeader C x :=
    RecoveryCosetReserve.leader_eq_of_sub_mem C (by simpa using hBC hz)
  have hr : copies C (x + z) (t - fun _ => ⟨z, hBC hz⟩) = copies C x t := by
    funext j
    change ((t j).val - z) + (x + z) = (t j).val + x
    abel
  have he : y + z = x + z - correctionLeader C x ↔ y = x - correctionLeader C x := by
    rw [show x + z - correctionLeader C x = x - correctionLeader C x + z by abel,
      add_left_inj]
  simp only [accepted, hc, hr, he, hv x z hz]

theorem half_invariant (hBC : B ≤ C) (k : Env) (u v : W → ℂ) (hu : Invariant B u)
    (hv : Invariant B v) : Invariant B (half s C q k u v) := by
  intro y z hz
  rw [half_split, half_split]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight z)]
    refine sum_congr rfl fun x _ => ?_
    let Z : I → C := fun _ => ⟨z, hBC hz⟩
    rw [← Equiv.sum_comp (Equiv.subRight Z)]
    exact sum_congr rfl fun t _ => accepted_shift C q hBC k u v hv y x z hz t
  · simp only [rejected, hu y z hz]


end

end FTQCLean.AharonovBenOr.NativeReset
