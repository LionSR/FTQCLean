/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Swaps

/-!
# Implementing the other three-site transformations

The inverse phase uses three ordinary phases on the same qubit.
The other two wires pay for waits at each of those ticks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

def invertBit := idle2.par (single .bitFlip) rfl
def applyPhase := idle2.par (single .phase) rfl
def allHadamards :=
  ((single .hadamard).par (single .hadamard) rfl).par (single .hadamard) rfl

theorem invertBit_exact : invertBit.Exact (permutation last).val := by
  have h := idle2_exact.par (single_exact .bitFlip) rfl
  rw [← identity_perm (X := Pair)] at h
  exact fun _ ht => (h _ ht).trans (parallel_perm (Equiv.refl Pair) flip)

theorem applyPhase_exact : applyPhase.Exact phase3.val :=
  idle2_exact.par (single_exact .phase) rfl

theorem allHadamards_exact : allHadamards.Exact walsh.val :=
  ((single_exact .hadamard).par (single_exact .hadamard) rfl).par (single_exact .hadamard) rfl

theorem three_phases :
    ((phase3⁻¹ : U₃).val) = phase3.val * (phase3.val * phase3.val) := by
  rw [coe_inv', phase3_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : x.2 = true
  · simp [mark, hx, Complex.I_mul_I]
  simp [mark, hx]

theorem inversePhase_exact :
    ((applyPhase.seq applyPhase).seq applyPhase).Exact (phase3⁻¹ : U₃).val := by
  rw [three_phases]
  exact (applyPhase_exact.seq applyPhase_exact).seq applyPhase_exact

theorem last_inverse : (permutation last)⁻¹ = permutation last := by
  rw [← permutation_inv]
  rfl

theorem toffoli_inverse : (permutation toffoli)⁻¹ = permutation toffoli :=
  exchange_inv top below

end

end FTQCLean.AharonovBenOr.CSSGates
