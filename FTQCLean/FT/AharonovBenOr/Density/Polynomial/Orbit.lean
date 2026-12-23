/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Exchange

/-!
# Dynamics of the exchange and its Fourier conjugate

A two-dimensional invariant space gives the recurrence without
diagonalizing a matrix or selecting a branch of an angle.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def turn (a b : N) (F : Un) : Un :=
  exchange a b * (F * exchange a b * F⁻¹)

variable (F : Matrix.unitaryGroup N ℂ) (h : a ≠ b)

omit [Fintype N] [DecidableEq N] in
theorem gap_sub (a b : N) (v w : N → ℂ) :
    gap a b (v - w) = gap a b v - gap a b w := by
  simp only [gap, Pi.sub_apply]
  ring

omit [Fintype N] [DecidableEq N] in
theorem gap_smul (a b : N) (z : ℂ) (v : N → ℂ) :
    gap a b (z • v) = z * gap a b v := by
  simp only [gap, Pi.smul_apply, smul_eq_mul, mul_sub]

include h

theorem turn_apply (v : N → ℂ) :
    (turn a b F : Mat) *ᵥ v =
      (exchange a b : Mat) *ᵥ
        (v - gap a b ((F : Mat)ᴴ *ᵥ v) • ((F : Mat) *ᵥ direction a b)) := by
  rw [turn, Submonoid.coe_mul, ← mulVec_mulVec, Submonoid.coe_mul, ← mulVec_mulVec,
    Submonoid.coe_mul, ← mulVec_mulVec, coe_inv', reflect h ((F : Mat)ᴴ *ᵥ v),
    mulVec_sub, mulVec_smul, mulVec_mulVec, mul_conjTranspose_self' F.property, one_mulVec]

local notation "D₀" => direction a b
local notation "D₁" => ((F : Matrix N N ℂ) *ᵥ direction a b)
local notation "U₀" => (turn a b F : Matrix N N ℂ)
local notation "κ" => gap a b D₁
local notation "ν" => gap a b ((F : Matrix N N ℂ)ᴴ *ᵥ D₀)

theorem turn_direction :
    U₀ *ᵥ D₀ = (κ * ν - 1) • D₀ - ν • D₁ := by
  rw [turn_apply F h, reflect h, gap_sub, gap_smul, gap_direction h]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem turn_image : U₀ *ᵥ D₁ = κ • D₀ - D₁ := by
  rw [turn_apply F h, mulVec_mulVec, conjTranspose_mul_self' F.property, one_mulVec,
    gap_direction h, reflect h, gap_sub, gap_smul]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem turn_two :
    (U₀ ^ 2) *ᵥ D₀ = (κ * ν - 2) • (U₀ *ᵥ D₀) - D₀ := by
  rw [sq, ← mulVec_mulVec, turn_direction F h, mulVec_sub, mulVec_smul,
    mulVec_smul, turn_direction F h, turn_image F h]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

end FTQCLean.AharonovBenOr.PolynomialDensity
