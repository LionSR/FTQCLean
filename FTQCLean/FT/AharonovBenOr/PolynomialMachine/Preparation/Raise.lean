/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.FourierBody

/-!
# Degree increase using connected degree reduction

The inverse logical Fourier on degree d followed by a weighted
physical Fourier raises the degree without changing any label.
The first operation uses the joint transfer, including its private
copied registers and every charged wait.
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

theorem cancel_logical_fourier (p : ℕ) [Fact p.Prime] :
    weightedFourier p 1 * weightedFourier p (-1) = 1 := by
  have he : weightedFourier p (-1) = (weightedFourier p 1)ᴴ := by
    ext x y
    rw [weightedFourier_apply, weightedFourier_adjoint_apply, Units.val_neg, neg_mul, mul_neg]
  rw [he]
  exact Matrix.mem_unitaryGroup_iff.mp (weightedFourier_unitary p 1)

variable [Nonempty I]

def physicalRaise : LevelReduction.Program G₁ Letters Letters :=
  (f.physicalFourier (-1)).seq (spin fun i => f.weights i * 1)

theorem physical_raise_moves (hk : 0 < f.budget) :
    Moves f.physicalRaise 1 f.encodeWord f.highEncoding := by
  have he : (weightedFourierCircuit p (fun i => f.weights i * 1)).op *
      (f.encodeWord * weightedFourier p (-1)) = f.highEncoding := by
    rw [← Matrix.mul_assoc, f.spin_weighted_high 1, Matrix.mul_assoc,
      cancel_logical_fourier, Matrix.mul_one]
  have hs : Moves (spin fun i => f.weights i * 1) 1 (f.encodeWord * weightedFourier p (-1))
      f.highEncoding := by
    conv_rhs => rw [← he]
    exact spin_moves _ _
  intro n A hn ha
  exact Moves.seq (f.physical_fourier_moves hk (-1)) hs hn ha

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
