/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Orbit

/-!
# Infinitely many phase classes from two exchange gates

A scalar power would be unchanged by conjugation by the first
reflection. That conjugation also inverts it, forcing a genuine
return at twice the exponent.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

variable (F : Matrix.unitaryGroup N ℂ)

local notation "D₀" => direction a b
local notation "D₁" => ((F : Matrix N N ℂ) *ᵥ direction a b)
local notation "U₀" => (turn a b F : Matrix N N ℂ)
local notation "κ" => gap a b D₁
local notation "ν" => gap a b ((F : Matrix N N ℂ)ᴴ *ᵥ D₀)


def Overlap (a b : N) (F : Un) : Prop :=
  gap a b ((F : Mat) *ᵥ direction a b) * gap a b ((F : Mat)ᴴ *ᵥ direction a b) = 4 / 17

theorem orbit (h : a ≠ b) (ho : Overlap a b F) :
    Orbit (fun n => gap a b ((U₀ ^ n) *ᵥ D₀)) := by
  change κ * ν = 4 / 17 at ho
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_zero, one_mulVec, gap_direction h]
  · rw [pow_one, turn_direction F h, gap_sub, gap_smul, gap_smul, gap_direction h,
      mul_comm ν κ, ho]
    ring
  intro n
  rw [pow_add, ← mulVec_mulVec, turn_two F h, ho, mulVec_sub, mulVec_smul, gap_sub,
    gap_smul, mulVec_mulVec, ← pow_succ]

theorem exchange_inverts (a b : N) :
    exchange a b * turn a b F * (exchange a b)⁻¹ = (turn a b F)⁻¹ := by
  simp only [turn, _root_.mul_inv_rev, inv_inv, exchange_inv, ← mul_assoc,
    exchange_twice, one_mul]

theorem no_scalar_power (h : a ≠ b) (ho : Overlap a b F) (n : ℕ) (hn : 0 < n) (c : ℂ) :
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
  apply (orbit F h ho).no_return (n + n) (by omega)
  rw [← SubmonoidClass.coe_pow, he, Submonoid.coe_one, one_mulVec, gap_direction h]

theorem infinite_classes [Nonempty N] (h : a ≠ b) (ho : Overlap a b F)
    (hr : exchange a b ∈ K) (hf : F ∈ K) : ¬ FiniteModPhases (K : Set Un) :=
  not_finiteModPhases_of_pow
    (fun n => K.pow_mem (K.mul_mem hr (K.mul_mem (K.mul_mem hf hr) (K.inv_mem hf))) n)
    (no_scalar_power F h ho)

end

end FTQCLean.AharonovBenOr.PolynomialDensity
