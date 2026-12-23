/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Phase
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome

/-!
# The physical one-coordinate Fourier operation

Only the entries on its zero row enter the density proof.
The opposite unit coefficient implements its adjoint.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

def fourier (c : Fˣ) : U₂ :=
  ⟨(1 : Matrix F F ℂ) ⊗ₖ weightedFourier p c, Matrix.kronecker_mem_unitary
    (one_mem (Matrix.unitaryGroup F ℂ)) (weightedFourier_unitary _ _)⟩

theorem weighted_adjoint (c : Fˣ) :
    (weightedFourier p c)ᴴ = weightedFourier p (-c) := by
  ext x y
  rw [weightedFourier_adjoint_apply, weightedFourier_apply, Units.val_neg, neg_mul, mul_neg]

theorem fourier_inverse (c : Fˣ) : (fourier c)⁻¹ = fourier (-c) := by
  apply Subtype.ext
  rw [coe_inv']
  change ((1 : Matrix F F ℂ) ⊗ₖ weightedFourier p c)ᴴ =
    (1 : Matrix F F ℂ) ⊗ₖ weightedFourier p (-c)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, weighted_adjoint]

def amplitude (p : ℕ) : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

theorem amplitude_square : (p : ℂ) * (amplitude p * amplitude p) = 1 := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := Real.mul_self_sqrt (Nat.cast_nonneg p)
  rw [amplitude, ← mul_inv, ← Complex.ofReal_mul, h, Complex.ofReal_natCast, mul_inv_cancel₀ hn]

theorem entry (a b x : F) :
    (fourier (1 : Fˣ)).val (a, 0) (b, x) = if a = b then amplitude p else 0 := by
  change ((1 : Matrix F F ℂ) ⊗ₖ weightedFourier p 1) _ _ = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, weightedFourier_apply, amplitude,
    AddChar.map_zero_eq_one]

theorem mixes : Mixes (fourier (1 : Fˣ)) := by
  have hn : amplitude p ≠ 0 := fun h => by
    have hv := amplitude_square (p := p)
    simp [h] at hv
  refine ⟨(0, 0), (0, 0), (0, 1), by simp, ?_, ?_⟩ <;> simp [entry, hn]

end

end FTQCLean.AharonovBenOr.PrimeGates
