/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Order

/-!
# Testing an exchange and its Fourier conjugate

The obstruction applies at positive even powers as well. A
return up to a scalar is enough to force a genuine return.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

namespace RationalTurn

variable {a b : N} {p : ℕ} [Fact p.Prime] {k : ℤ}
variable (F : Matrix.unitaryGroup N ℂ)

local notation "D₀" => direction a b
local notation "D₁" => ((F : Matrix N N ℂ) *ᵥ direction a b)
local notation "U₀" => (turn a b F : Matrix N N ℂ)
local notation "κ" => gap a b D₁
local notation "ν" => gap a b ((F : Matrix N N ℂ)ᴴ *ᵥ D₀)

theorem orbit (h : a ≠ b) :
    Trace (fun n => gap a b ((U₀ ^ n) *ᵥ D₀)) (κ * ν - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_zero, one_mulVec, gap_direction h]
  · rw [pow_one, turn_direction F h, gap_sub, gap_smul, gap_smul, gap_direction h,
      mul_comm ν κ]
    ring
  intro n
  rw [pow_add, ← mulVec_mulVec, turn_two F h, mulVec_sub, mulVec_smul, gap_sub,
    gap_smul, mulVec_mulVec, ← pow_succ]

theorem no_scalar_power (h : a ≠ b) (ht : (p : ℂ) * (κ * ν - 2) = k)
    (hk : (k : ZMod p) ≠ 0) (n : ℕ) (hn : 0 < n) (c : ℂ) :
    ((turn a b F ^ n : Un) : Mat) ≠ c • 1 := by
  intro hc
  have hi : exchange a b * turn a b F ^ n * (exchange a b)⁻¹ = turn a b F ^ n := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hc, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  rw [← conj_pow, exchange_inverts, inv_pow] at hi
  have he : turn a b F ^ (n + n) = 1 := by
    rw [pow_add]
    exact (congrArg (· * turn a b F ^ n) hi.symm).trans (inv_mul_cancel _)
  apply (orbit F h).no_return ht hk (n + n) (by omega)
  rw [← SubmonoidClass.coe_pow, he, Submonoid.coe_one, one_mulVec, gap_direction h]

theorem infinite_classes [Nonempty N] (h : a ≠ b) (ht : (p : ℂ) * (κ * ν - 2) = k)
    (hk : (k : ZMod p) ≠ 0)
    (hr : exchange a b ∈ K) (hf : F ∈ K) : ¬ FiniteModPhases (K : Set Un) :=
  not_finiteModPhases_of_pow
    (fun n => K.pow_mem (K.mul_mem hr (K.mul_mem (K.mul_mem hf hr) (K.inv_mem hf))) n)
    (no_scalar_power F h ht hk)

end RationalTurn

end

end FTQCLean.AharonovBenOr.PolynomialDensity
