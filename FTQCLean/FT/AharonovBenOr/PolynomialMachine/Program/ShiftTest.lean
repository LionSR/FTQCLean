/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Lower

/-!
# A missing feed-forward causes an observable error

For the legal all-ones high-degree record, leaving the auxiliary
unchanged gives a wrong logical label. This is a control for the
connected correction step, even if the residual scalar could vary
with the record.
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

theorem transfer_needs_shift (z : ℂ) :
    rows f.transferInput (fun _ => 1) ≠ z • f.encodeWord := by
  intro h
  have he := congrArg (fun A : Matrix Wd κ ℂ => A 0 1) h
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have h₀ : f.evalWord 0 = 0 := f.eval_const 0
  rw [f.transfer_apply, add_zero, f.label_entry hd, f.eval_const,
    ite_eq_left ⟨f.const_rs _ _, rfl⟩, syndromeTarget,
    ite_eq_left ((Low).toAddSubgroup.zero_mem), Matrix.smul_apply] at he
  change _ = z • polynomialLabelKet f.points f.nz f.degree 1 0 at he
  rw [f.label_entry (by omega), h₀, ite_eq_right (fun h => zero_ne_one h.2), smul_zero] at he
  exact mul_ne_zero (amp_nonzero _) (amp_nonzero _) he

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
