/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Matrix

/-!
# A complex rank-one unitary for matching columns

For x and y of unit norm put d = x − y and c = ⟨d,x⟩.
The factor c⁻¹ is total. Identical columns give the identity.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

noncomputable section

open scoped ComplexOrder

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

def correction (v : N → ℂ) (c : ℂ) : Mat :=
  1 - c⁻¹ • vecMulVec v (star v)

omit [DecidableEq N] in
theorem identity (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    star (x - y) ⬝ᵥ (x - y) = star (x - y) ⬝ᵥ x + star (star (x - y) ⬝ᵥ x) := by
  rw [star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hx, hy, star_sub,
    star_one, ← Matrix.star_dotProduct x y]
  abel

theorem cancel (c : ℂ) : star (c⁻¹) * c⁻¹ * (c + star c) = star (c⁻¹) + c⁻¹ := by
  by_cases h : c = 0
  · simp [h]
  have hs : star c ≠ 0 := star_ne_zero.mpr h
  rw [star_inv₀]
  field_simp

theorem correction_unitary {v : N → ℂ} {c : ℂ} (h : star v ⬝ᵥ v = c + star c) :
    correction v c ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, correction,
    conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec,
    star_star, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul,
    smul_smul, smul_smul, cancel, add_smul]
  abel

theorem correction_mul (v : N → ℂ) (c : ℂ) (z : N → ℂ) :
    correction v c *ᵥ z = z - (c⁻¹ * (star v ⬝ᵥ z)) • v := by
  rw [correction, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, ← smul_smul]
  congr 2
  funext i
  exact mul_comm _ _

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column
