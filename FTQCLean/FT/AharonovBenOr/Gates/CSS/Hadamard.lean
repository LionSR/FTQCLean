/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Cube
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Three single-qubit Hadamards on the cube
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

local notation "s₂" => Complex.invSqrtTwo

def hadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i && j then -s₂ else s₂

theorem hadamard_star : hadamardᴴ = hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard]

theorem hadamard_square : hadamard * hadamard = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
      Complex.invSqrtTwo_mul_self]

def had : U₁ :=
  ⟨hadamard, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamard_star]
    exact hadamard_square⟩

def walsh : U₃ :=
  ⟨(hadamard ⊗ₖ hadamard) ⊗ₖ hadamard,
    Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary had.property had.property)
      had.property⟩

theorem walsh_star : walsh⁻¹ = walsh := by
  apply Subtype.ext
  rw [coe_inv']
  change ((hadamard ⊗ₖ hadamard) ⊗ₖ hadamard)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hadamard_star]
  rfl

theorem walsh_entries (x y : Cube) : walsh.val x y =
    hadamard x.1.1 y.1.1 * hadamard x.1.2 y.1.2 * hadamard x.2 y.2 := rfl

end

end FTQCLean.AharonovBenOr.CSSGates
