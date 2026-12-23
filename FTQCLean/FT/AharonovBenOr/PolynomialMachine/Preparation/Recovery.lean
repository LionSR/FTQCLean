/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Dit
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.FourierBody
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetSector

/-!
# An actual two-syndrome recovery program

The two raw records are supplied in different Fourier frames. A
single shared budget covers both preparations, processing, rotations,
waits and discards. An additional input column disturbance can be
carried through every layer using the same window.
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

local notation "Rot" => weightedFourierCircuit p f.weights

theorem disturbed_translated (e z : Wd) :
    f.disturbed e z = translated e (syndromePhaseError p z * f.encodeWord) := by
  ext x a
  rw [f.disturbed_apply, translated, Matrix.of_apply, syndromePhaseError, Matrix.diagonal_mul,
    dotProduct, AddChar.map_sum_eq_prod]
  rfl

theorem forward_translate (e : Wd) (U : Matrix Wd J ℂ) :
    forwardMatrix (Equiv.addRight e) * U = translated e U := by
  ext x j
  rw [pre_map, Equiv.addRight_symm_apply, translated, Matrix.of_apply, sub_eq_add_neg]

theorem phase_translated (z : Wd) : (Rot).op * (syndromePhaseError p z * f.encodeWord) =
    translated (weightedFourierPhaseShift p f.weights z) ((Rot).op * f.encodeWord) := by
  rw [← Matrix.mul_assoc, weightedFourierCircuit_phaseError, Matrix.mul_assoc]
  exact forward_translate _ _

theorem supported_dit (z : Wd) :
    SupportedRows Low (syndromePhaseError p z * f.encodeWord) := by
  intro x hx a
  rw [syndromePhaseError, Matrix.diagonal_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra h
    exact hx (f.dit_support (a, x) h))

theorem supported_phase : SupportedRows High ((Rot).op * f.encodeWord) := by
  intro x hx a
  by_contra h
  exact hx (f.phase_support (a, x) h)

variable [Nonempty I]

def physicalRepair : LevelReduction.Program G₁ Letters Letters :=
  (((ditPass Low).seq (spin f.weights)).seq (ditPass High)).seq
    (spin fun i => -f.weights i)

theorem repair_moves (hk : 0 < f.budget) {e z : Wd}
    (he : hammingNorm e ≤ f.budget) (hz : hammingNorm z ≤ f.budget) :
    Moves f.physicalRepair 1 (f.disturbed e z) f.encodeWord := by
  have h₂ : Moves (spin f.weights) 1 (syndromePhaseError p z * f.encodeWord)
      (translated (weightedFourierPhaseShift p f.weights z) ((Rot).op * f.encodeWord)) := by
    rw [← f.phase_translated]
    exact spin_moves _ _
  have hz' : hammingNorm (weightedFourierPhaseShift p f.weights z) ≤ f.budget := by
    rwa [hammingNorm_weightedFourierPhaseShift]
  have h₄ : Moves (spin fun i => -f.weights i) 1 ((Rot).op * f.encodeWord) f.encodeWord := by
    have h : (Rot).opᴴ * (Rot).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p f.weights).op_mem_unitaryGroup
    have eq : (Rot).opᴴ * ((Rot).op * f.encodeWord) = f.encodeWord := by
      rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    conv_rhs => rw [← eq]
    exact unspin_moves _ _
  rw [disturbed_translated]
  intro n A hn ha
  exact Moves.seq (Moves.seq (Moves.seq (dit_moves (f.supported_dit z) he hk f.dit_dist) h₂)
    (dit_moves f.supported_phase hz' hk f.phase_dist)) h₄ hn ha

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
