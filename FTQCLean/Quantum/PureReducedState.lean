/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import QICLean.Algebra.PartialTrace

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
  have hΨΨ : Ψ * Ψ = Ψ := by
    rw [hΨ, vecMulVec_mul_vecMulVec, hψ, one_smul]
  have hΨh : Ψᴴ = Ψ := by
    rw [hΨ, conjTranspose_vecMulVec, star_star]
  set P : Matrix (A × B) (A × B) ℂ := (1 - Ψ) ⊗ₖ 1 with hP
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, conjTranspose_one, hΨh]
  have h0 : P * ρ * Pᴴ = 0 := by
    refine (hρ.mul_mul_conjTranspose_same P).trace_eq_zero_iff.1 ?_
    rw [hPh, ← trace_partialTraceRight, hP, partialTraceRight_kronecker_one_mul_mul, h]
    rw [Matrix.mul_smul, sub_mul, hΨΨ, one_mul, sub_self, smul_zero, zero_mul, trace_zero]
  have h1 : ρ * P = 0 := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hρ.nonneg
    rw [star_eq_conjTranspose] at hC
    have h2 : C * P = 0 := by
      refine conjTranspose_mul_self_eq_zero.1 ?_
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, ← hC, hPh,
        ← Matrix.mul_assoc]
      rwa [hPh] at h0
    rw [hC, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hK : (1 : Matrix (A × B) (A × B) ℂ) - P = Ψ ⊗ₖ 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [hP, Matrix.sub_apply, kronecker_apply,
      ← one_kronecker_one (α := ℂ) (m := A) (n := B)]
    ring
  have h2 : ρ * (Ψ ⊗ₖ 1) = ρ := by rw [← hK, mul_sub, h1, mul_one, sub_zero]
  have h3 : (Ψ ⊗ₖ 1) * ρ = ρ := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, hρ.1.eq, conjTranspose_kronecker, hΨh, conjTranspose_one] at this
  have h4 : ∀ a b y, ρ (a, b) y = ψ a * ∑ c, star (ψ c) * ρ (c, b) y := fun a b y => by
    conv_lhs => rw [← h3]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single b (fun d _ hd => by simp [hd.symm]) (by simp)]
    simp [hΨ, vecMulVec_apply, mul_assoc]
  have h5 : ∀ x a b, ρ x (a, b) = (∑ c, ρ x (c, b) * ψ c) * star (ψ a) := fun x a b => by
    conv_lhs => rw [← h2]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single b (fun d _ hd => by simp [hd]) (by simp)]
    simp [hΨ, vecMulVec_apply, mul_assoc]
  set σ : B → B → ℂ := fun b b' => ∑ c, star (ψ c) * ∑ d, ρ (c, b) (d, b') * ψ d
  have h6 : ∀ a b a' b', ρ (a, b) (a', b') = ψ a * star (ψ a') * σ b b' := fun a b a' b' => by
    rw [h4]
    simp only [σ, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [h5, sum_mul, mul_sum, mul_sum]
    exact sum_congr rfl fun d _ => by ring
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h7 : ∑ c, ψ c * star (ψ c) = 1 := by
    rw [← hψ]
    exact sum_congr rfl fun c _ => mul_comm _ _
  rw [kronecker_apply, partialTraceLeft_apply, h6]
  simp only [h6, ← sum_mul, h7, one_mul]
  rfl

end Matrix
