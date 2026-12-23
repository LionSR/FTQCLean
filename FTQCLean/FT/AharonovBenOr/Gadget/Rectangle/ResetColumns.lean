/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanNativeReserve
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryAttachment

/-!
# The actual clean private-report circuit on arbitrary input words

Every extracted copy has the coset of the input, even when that
coset has no correctable representative. The measured hidden record
fixes the discarded word and the private workspace. It does not
contain another copy of the retained data word.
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

local instance ccfirstInst1 : DecidableEq Env := inferInstance
local instance ccfirstInst2 : Fintype Env := inferInstance
local instance reportCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

def garbage (b : W) (raw : I → W) : Env :=
  (outputSplit (PrivateReports.reported C q ((0, b), raw))).2

theorem data_garbage (x b : W) (raw : I → W) :
    outputSplit (PrivateReports.reported C q ((x, b), raw)) =
      (x, garbage C q b raw) := by
  refine Prod.ext rfl ?_
  unfold garbage
  rw [← setData_reported C q x 0 b raw]
  funext a
  exact ite_eq_right a.property

def redirect (x b : W) : W × W :=
  wireAction (decide (q < hammingNorm (correctionLeader C x))) (correctionLeader C x) (x, b)

def copies (x : W) (t : I → C) : I → W := fun j => (t j).val + x

theorem common_action (x b : W) (t : I → C) :
    schedulePerm (PrivateReports.reportAndUse C q s.order)
      (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) =
    PrivateReports.reported C q (redirect C q x b, copies C x t) := by
  let v := schedulePerm (extractionSchedule s.visits)
    (wordBasis.symm (x, fun j => (t j).val))
  have hv := extraction_complete s.visits s.visits_nodup s.all_visits
    (wordBasis.symm (x, fun j => (t j).val))
  rw [Equiv.apply_symm_apply] at hv
  have hd : (fun i => v (none, i)) = x := congrArg Prod.fst hv
  have hr : (fun j i => v (some j, i)) = copies C x t := congrArg Prod.snd hv
  let raw := copies C x t
  change schedulePerm (PrivateReports.reportAndUse C q s.order)
    (PrivateReports.prepared (((fun i => v (none, i)), b), fun j i => v (some j, i))) = _
  rw [hd, hr]
  have hw := native_common_wireAction C q s.order s.order_nodup s.all_lanes x b raw
    (fun j => by simpa only [raw, copies, add_sub_cancel_right] using (t j).property)
  have he := PrivateReports.reportAndUse_reported C q s.order s.order_nodup s.all_lanes (x, b) raw
  exact he.trans (congrArg (fun z => PrivateReports.reported C q (z, raw)) hw)

theorem clean_entry (x b y : W) (t : I → C) (k : Env) :
    eval (tailGates C q s.order) (outputSplit.symm (y, k))
      (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) =
    if y = (redirect C q x b).1 ∧ k = garbage C q (redirect C q x b).2 (copies C x t)
    then 1 else 0 := by
  rw [tailGates, eval_addressed, Qudit.permMatrix_apply, common_action]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [Equiv.symm_apply_eq, data_garbage, Prod.mk.injEq]

/-- Every work amplitude of one clean half with a coherent reserve. -/
def half (k : Env) (u v : W → ℂ) (y : W) : ℂ :=
  ∑ b, u b * ditRun p s C q b (fun a : Unit × W => v a.2) ((), outputSplit.symm (y, k))

theorem half_entry (k : Env) (u v : W → ℂ) (y : W) :
    half s C q k u v y =
      ∑ x, ∑ t : I → C, ∑ b,
        if y = (redirect C q x b).1 ∧ k = garbage C q (redirect C q x b).2 (copies C x t)
        then u b * (targetAmplitude C * v x) else 0 := by
  change (∑ b, u b * ∑ x : W, ∑ t : I → C,
      eval (tailGates C q s.order) (outputSplit.symm (y, k))
        (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) *
          (targetAmplitude C * v x)) = _
  simp only [Finset.mul_sum, clean_entry, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end

end FTQCLean.AharonovBenOr.NativeReset
