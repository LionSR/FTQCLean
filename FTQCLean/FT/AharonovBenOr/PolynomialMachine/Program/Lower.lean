/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Transfer

/-!
# Coherent high-to-low identity on every retained record

For every legal raw word the resulting map on logical columns is the
same scalar times the low encoder. The scalar is independent of the
logical input and the record. Illegal clean records give zero.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

def transferScale : ℂ :=
  syndromeAmplitude (zeroLabelCode f.points f.nz (2 * f.degree)).toAddSubgroup *
    syndromeAmplitude (Low).toAddSubgroup /
      syndromeAmplitude (zeroLabelCode f.points f.nz f.degree).toAddSubgroup

theorem transfer_output {r : Wd} (hr : r ∈ High) (y : Wd) (a : κ) :
    rows f.transferInput r (y - fun _ => f.evalWord r) a =
      f.transferScale * f.encodeWord y a := by
  classical
  let z := y - (fun _ => f.evalWord r)
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have hd' : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have he : f.evalWord (r + z) = f.evalWord y := by
    unfold z
    rw [eval_add, eval_sub, eval_const]
    abel
  rw [transfer_apply]
  change polynomialLabelKet f.points f.nz (2 * f.degree) a (r + z) *
    syndromeTarget (Low).toAddSubgroup z =
      f.transferScale * polynomialLabelKet f.points f.nz f.degree a y
  rw [f.label_entry hd', f.label_entry hd, he]
  by_cases hy : y ∈ Low
  · have hz : z ∈ Low := (f.low_shift _ _).mpr hy
    have hh := (High).add_mem hr (f.low_high hz)
    rw [syndromeTarget, ite_eq_left (show z ∈ (Low).toAddSubgroup from hz)]
    simp only [hh, hy, true_and]
    split
    · exact (div_mul_cancel₀ _ (amp_nonzero _)).symm
    · rw [zero_mul, mul_zero]
  · have hz : z ∉ Low := mt (f.low_shift _ _).mp hy
    rw [syndromeTarget, ite_eq_right (show z ∉ (Low).toAddSubgroup from hz),
      mul_zero, ite_eq_right (fun h => hy h.1), mul_zero]

theorem transfer_record {r : Wd} (hr : r ∈ High) :
    decided f.transferDecision r * rows f.transferInput r =
      f.transferScale • f.encodeWord := by
  have hr' := f.transfer_agrees (s := ∅) (by simp) hr (fun _ _ => rfl)
  ext y a
  rw [decided, perm_pull, Matrix.smul_apply]
  unfold transferDecision
  rw [hr']
  have he : (fun i => (Equiv.addRight (f.evalWord r)).symm (y i)) =
      y - (fun _ => f.evalWord r) := by
    funext i
    exact (Equiv.addRight _).symm_apply_eq.mpr (sub_add_cancel _ _).symm
  rw [he]
  exact f.transfer_output hr y a

theorem transfer_effective {k : ℕ} (hk : k ≤ 2 * f.budget) :
    Effective f.transferDecision k f.transferInput f.encodeWord := by
  intro s hs r
  by_cases hr : r ∈ High
  · refine Or.inr ⟨f.transfer_reliable (hs.trans hk) hr, ?_⟩
    rw [f.transfer_record hr]
    exact Submodule.smul_mem _ _ (window_unit _ _)
  exact Or.inl (f.transfer_support r hr)

variable [Nonempty I]

def lower (P : LevelReduction.Program G₁ ∅ₚ Letters) : LevelReduction.Program G₁ Letters Letters :=
  interact (cell p) (cell p) f.transferDecision P (subtractIntoRaw p)

theorem lower_moves {P : LevelReduction.Program G₁ ∅ₚ Letters} {k : ℕ} (hk : k ≤ 2 * f.budget)
    (hp : Source P (uniformColumn Low) k) :
    Moves (f.lower P) k f.highEncoding f.encodeWord :=
  interact_moves _ _ _ hp _ (f.transfer_effective hk)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
