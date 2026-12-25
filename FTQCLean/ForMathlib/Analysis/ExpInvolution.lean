/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The exponential of an involution
-/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The exponential of a multiple of an involution: `exp (z A) = cosh z + sinh z A` when
`A * A = 1`. -/
theorem exp_smul_of_mul_self_eq_one {A : 𝔸} (hA : A * A = 1) (z : ℂ) :
    NormedSpace.exp (z • A) = Complex.cosh z • (1 : 𝔸) + Complex.sinh z • A := by
  have hpow : ∀ k : ℕ, A ^ (2 * k) = 1 := fun k => by rw [pow_mul, sq, hA, one_pow]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)
  have he : HasSum (fun k => ((2 * k).factorial⁻¹ : ℂ) • (z • A) ^ (2 * k))
      (Complex.cosh z • (1 : 𝔸)) := by
    refine ((Complex.hasSum_cosh z).smul_const (1 : 𝔸)).congr_fun fun k => ?_
    rw [smul_pow, hpow, smul_smul, div_eq_inv_mul]
  have ho : HasSum (fun k => ((2 * k + 1).factorial⁻¹ : ℂ) • (z • A) ^ (2 * k + 1))
      (Complex.sinh z • A) := by
    refine ((Complex.hasSum_sinh z).smul_const A).congr_fun fun k => ?_
    rw [smul_pow, pow_succ A, hpow, one_mul, smul_smul, div_eq_inv_mul]
  exact h.unique (he.even_add_odd ho)
