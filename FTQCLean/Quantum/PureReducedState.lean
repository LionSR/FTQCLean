/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.Support.MarginalSupport

/-!
# A pure reduced state

If the reduced state on `A` of a state on `A` and `B` is pure, then the state is a product.

## Main statements

* `Matrix.eq_kronecker_of_partialTraceRight`: the statement above, for positive matrices with any
  trace.

This is general quantum information and can move to QICLean later.
-/

open Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace Matrix

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **A pure state on `A` has no correlation with `B`.** If the reduced state on `A` of the positive
matrix `ρ` is `w |ψ⟩⟨ψ|` for a unit vector `ψ`, then `ρ` is the product of `|ψ⟩⟨ψ|` and its reduced
state on `B`. -/
theorem eq_kronecker_of_partialTraceRight {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    {ψ : A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {w : ℂ}
    (h : partialTraceRight ρ = w • vecMulVec ψ (star ψ)) :
    ρ = vecMulVec ψ (star ψ) ⊗ₖ partialTraceLeft ρ := by
  classical
  set Ψ : Matrix A A ℂ := vecMulVec ψ (star ψ) with hΨ
  have hΨΨ : Ψ * Ψ = Ψ := by rw [hΨ, vecMulVec_mul_vecMulVec, hψ, one_smul]
  have hΨh : Ψᴴ = Ψ := by rw [hΨ, conjTranspose_vecMulVec, star_star]
  -- `Ψ ⊗ 1` fixes `ρ`, since `tr ((1 - Ψ) ⊗ 1) ρ = 0`
  have h0 : ((1 - Ψ) ⊗ₖ (1 : Matrix B B ℂ)) * ρ = 0 := by
    refine hρ.proj_mul_eq_zero_of_trace_eq_zero ?_ ?_ ?_
    · rw [IsHermitian, conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one,
        conjTranspose_one, hΨh]
    · rw [← mul_kronecker_mul, Matrix.mul_one,
        show (1 - Ψ) * (1 - Ψ) = 1 - Ψ by simp [sub_mul, mul_sub, hΨΨ]]
    · have := partialTraceRight_kronecker_one_mul_mul (1 - Ψ) 1 ρ
      rw [one_kronecker_one, Matrix.mul_one, h, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.one_mul, hΨΨ, sub_self, smul_zero] at this
      rw [← trace_partialTraceRight, this, trace_zero]
  have h1 : (Ψ ⊗ₖ 1) * ρ = ρ := by
    conv_rhs => rw [← Matrix.one_mul ρ, ← one_kronecker_one, ← sub_add_cancel 1 Ψ, add_kronecker,
      Matrix.add_mul, h0, zero_add]
  have h2 : ρ * (Ψ ⊗ₖ 1) = ρ := by
    simpa [conjTranspose_mul, conjTranspose_kronecker, hΨh, hρ.1.eq] using
      congrArg conjTranspose h1
  -- so `ρ = V (Vᴴ ρ V) Vᴴ = Ψ ⊗ Vᴴ ρ V` for `V = ψ ⊗ 1`
  let V : Matrix (A × B) B ℂ := of fun x b => if x.2 = b then ψ x.1 else 0
  have hK (σ : Matrix B B ℂ) : V * σ * Vᴴ = Ψ ⊗ₖ σ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [V, Matrix.mul_apply, hΨ, vecMulVec_apply, apply_ite, mul_right_comm]
  have hV : V * Vᴴ = Ψ ⊗ₖ 1 := by rw [← hK, Matrix.mul_one]
  have h3 : ρ = Ψ ⊗ₖ (Vᴴ * ρ * V) := by
    rw [← hK, show V * (Vᴴ * ρ * V) * Vᴴ = V * Vᴴ * ρ * (V * Vᴴ) by simp only [Matrix.mul_assoc],
      hV, h1, h2]
  have hΨt : Ψ.trace = 1 := by rw [hΨ, trace_vecMulVec, dotProduct_comm, hψ]
  rw [h3, partialTraceLeft_kronecker, hΨt, one_smul]

end Matrix
