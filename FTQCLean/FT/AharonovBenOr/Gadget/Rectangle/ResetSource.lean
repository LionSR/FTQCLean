/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetHalf
import FTQCLean.FT.AharonovBenOr.Gadget.Target.RecoverySpace
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ChargedDitTail

/-!
# Reset on the actual source-conditioned work slice

Each clean syndrome factory can leave a different complex amplitude on
its own record. Those factors commute through the circuit. The reserved
block is a coherent sum in one Kraus operator, so one must sum the
amplitudes before checking invariance of the output.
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

local instance ccattachInst1 : DecidableEq Env := inferInstance
local instance ccattachInst2 : Fintype Env := inferInstance
local instance ccattachCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

open FactoryNoisyCompiledDitTail FactoryChargedDitTail
local notation "In" => JointExtractionFault.Input I p

theorem prepared_scalar (d : I → Source I p) (h : Quality d C ∅) (a : (prepare d).Index) :
    ∃ c : ℂ, (prepare d).op a = c • install (stock C) := by
  choose c hc using fun j => h.1 j (notMem_empty j) (a j)
  refine ⟨∏ j, c j, ?_⟩
  change install (fun j => (d j).ket (a j)) = _
  rw [funext hc]
  ext i j
  simp only [install, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
    Matrix.smul_apply]
  ring

variable {waits : List (PrivateReports.Site I p)} {s C q}
  (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)

theorem clean_cut (h : appendCharge H T = 0) (k : Env) (b v) :
    cut b (evalHistory T.steps) k (evalHistory H.steps * install (stock C)) *ᵥ v =
      fun x => ditRun p s C q b (fun a : Unit × W => v a.2) ((), outputSplit.symm (x, k)) := by
  have he := cut_eval b C (evalHistory H.steps) (evalHistory T.steps) k
    (fun a : Unit × W => v a.2) ()
  rw [← historyDit_eq_ditRun_of_charge_zero H T b h]
  exact he

theorem clean_attached (h : appendCharge H T = 0) (k : Env)
    (r : Source I p) (z : r.Label) (v : W → ℂ) :
    slice k (evalHistory T.steps * (attach r).op z * (evalHistory H.steps * install (stock C))) *ᵥ
      v = half s C q k (r.ket z) v := by
  rw [attached_slice, Matrix.sum_mulVec]
  funext y
  simp only [Matrix.smul_mulVec, clean_cut H T h, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, half]

/-- The scalar is independent of the data, including any external reference. -/
theorem clean_source (h : appendCharge H T = 0) (k : Env)
    (r : Source I p) (z : r.Label) (d : I → Source I p) (hd : Quality d C ∅)
    (a : (prepare d).Index) :
    ∃ c : ℂ, ∀ v : W → ℂ,
      slice k (evalHistory T.steps * (attach r).op z * (evalHistory H.steps * (prepare d).op a)) *ᵥ
        v = c • half s C q k (r.ket z) v := by
  obtain ⟨c, hc⟩ := prepared_scalar C d hd a
  refine ⟨c, fun v => ?_⟩
  rw [hc, Matrix.mul_smul, Matrix.mul_smul, map_smul, Matrix.smul_mulVec,
    clean_attached H T h]

variable (C : LinearCode (ZMod p) I)

omit [Fintype I] [DecidableEq I]

theorem inside_smul {v : W → ℂ} (hv : Inside C v) (c : ℂ) : Inside C (c • v) := by
  intro y h
  exact hv y (fun he => h (by simp [he]))

theorem invariant_smul {v : W → ℂ} (hv : Invariant C v) (c : ℂ) : Invariant C (c • v) := by
  intro y z hz
  simp only [Pi.smul_apply, hv y z hz]

theorem stock_inside (v : W → ℂ) (h : ∃ c : ℂ, v = c • syndromeTarget C.toAddSubgroup) :
    Inside C v := by
  obtain ⟨c, rfl⟩ := h
  exact inside_smul C (fun y hy => Classical.byContradiction fun hn =>
    hy (ite_eq_right (show y ∉ C.toAddSubgroup from hn))) c

theorem stock_invariant (v : W → ℂ) (h : ∃ c : ℂ, v = c • syndromeTarget C.toAddSubgroup) :
    Invariant C v := by
  obtain ⟨c, rfl⟩ := h
  classical
  refine invariant_smul C ?_ c
  intro y z hz
  have he : y + z ∈ C.toAddSubgroup ↔ y ∈ C.toAddSubgroup :=
    C.toAddSubgroup.add_mem_cancel_right hz
  exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)

end

end FTQCLean.AharonovBenOr.NativeReset
