/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Rotation
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Lower
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAffine

/-!
# A complete intercolumn logical Fourier body given a physical source

First rotate to the complementary polynomial code. Then run the
charged high-to-low mechanism. Arbitrary incoming faults and internal
marks share the same output support budget.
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

local notation "Rot" => weightedFourierCircuit p

theorem spin_high : (Rot f.weights).op * f.encodeWord = f.highEncoding * Qudit.fourier p := by
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have he : Fintype.card I - f.degree - 1 = 2 * f.degree := by rw [f.length]; omega
  ext x a
  have hh := congrFun (polynomialFourier_labelKet_eq_sum f.points f.inj f.nz hd a) x
  rw [he] at hh
  change ((Rot f.weights).op *ᵥ polynomialLabelKet f.points f.nz f.degree a) x = _
  refine hh.trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem rescale_encoding (c : κˣ) :
    Matrix.piKron (fun _ : I => forwardMatrix c.mulLeft) * f.encodeWord =
      f.encodeWord * forwardMatrix c.mulLeft := by
  ext x a
  rw [perm_pull, post_perm]
  exact f.scale_fiber a c x

theorem rescale_weight (c w : κˣ) :
    weightedFourier p (w * c) = weightedFourier p w * forwardMatrix c.mulLeft := by
  ext x y
  rw [post_perm, weightedFourier_apply, weightedFourier_apply, Units.val_mul, mul_assoc]
  rfl

theorem spin_weighted_high (c : κˣ) :
    (Rot (fun i => f.weights i * c)).op * f.encodeWord =
      f.highEncoding * weightedFourier p c := by
  have hs : (Rot (fun i => f.weights i * c)).op = (Rot f.weights).op *
      Matrix.piKron (fun _ : I => forwardMatrix c.mulLeft) := by
    rw [← fourier_tensor, ← fourier_tensor, Matrix.piKron_mul]
    exact congrArg Matrix.piKron (funext fun _ => rescale_weight c _)
  have he : Qudit.permMatrix c.mulLeft = forwardMatrix c.mulLeft := by
    ext x y
    rw [Qudit.permMatrix_apply, fwd]
  rw [hs, Matrix.mul_assoc, rescale_encoding, ← Matrix.mul_assoc, spin_high,
    Matrix.mul_assoc, weightedFourier, he]

variable [Nonempty I]

def connectedFourier (P : LevelReduction.Program G₁ ∅ₚ Letters) (c : κˣ) :
    LevelReduction.Program G₁ Letters Letters :=
  (spin fun i => f.weights i * c).seq (f.lower P)

theorem connected_fourier_moves {P : LevelReduction.Program G₁ ∅ₚ Letters}
    {k : ℕ} (hk : k ≤ 2 * f.budget) (hp : Source P (uniformColumn Low) k) (c : κˣ) :
    Moves (f.connectedFourier P c) k f.encodeWord (f.encodeWord * weightedFourier p c) := by
  have h : Moves (spin fun i => f.weights i * c) k f.encodeWord
      (f.highEncoding * weightedFourier p c) := by
    rw [← f.spin_weighted_high c]
    exact spin_moves _ _
  intro n A hn hA
  exact Moves.seq h (Moves.pre (f.lower_moves hk hp) _) hn hA

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
