/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import FTQCLean.Binary.F2
import Mathlib.Analysis.Complex.Basic

/-!
# Product states of two qubit registers

`tensorSum ψ₁ ψ₂` is the product state `ψ₁ ⊗ ψ₂` of two qubit registers `ι₁` and `ι₂`, as a
vector on the joint register `ι₁ ⊕ ι₂`.
-/

open Matrix

variable {ι₁ ι₂ : Type*}

/-- Tensor product of two state vectors `ψ₁` on `ι₁` and `ψ₂` on `ι₂`, yielding a state vector on
the two-block register `ι₁ ⊕ ι₂`. -/
def tensorSum {ι₁ ι₂ : Type*} (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    (ι₁ ⊕ ι₂ → F2) → ℂ :=
  fun s => ψ₁ (s ∘ Sum.inl) * ψ₂ (s ∘ Sum.inr)

theorem tensorSum_add_left (ψ₁ ψ₁' : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum (ψ₁ + ψ₁') ψ₂ = tensorSum ψ₁ ψ₂ + tensorSum ψ₁' ψ₂ := by
  ext s; simp [tensorSum, add_mul]

theorem tensorSum_add_right (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ ψ₂' : (ι₂ → F2) → ℂ) :
    tensorSum ψ₁ (ψ₂ + ψ₂') = tensorSum ψ₁ ψ₂ + tensorSum ψ₁ ψ₂' := by
  ext s; simp [tensorSum, mul_add]

theorem tensorSum_smul_left (c : ℂ) (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum (c • ψ₁) ψ₂ = c • tensorSum ψ₁ ψ₂ := by
  ext s; simp [tensorSum, mul_assoc]

theorem tensorSum_smul_right (c : ℂ) (ψ₁ : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum ψ₁ (c • ψ₂) = c • tensorSum ψ₁ ψ₂ := by
  ext s; simp [tensorSum]; ring

/-- Inner product of two-block product states factors across `ι₁ ⊕ ι₂`. -/
theorem star_tensorSum_dotProduct [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (ψ₁ ψ₁' : (ι₁ → F2) → ℂ) (ψ₂ ψ₂' : (ι₂ → F2) → ℂ) :
    star (tensorSum ψ₁ ψ₂) ⬝ᵥ tensorSum ψ₁' ψ₂' =
      (star ψ₁ ⬝ᵥ ψ₁') * (star ψ₂ ⬝ᵥ ψ₂') := by
  calc star (tensorSum ψ₁ ψ₂) ⬝ᵥ tensorSum ψ₁' ψ₂'
      = ∑ s : ι₁ ⊕ ι₂ → F2,
          (star (ψ₁ (s ∘ Sum.inl)) * ψ₁' (s ∘ Sum.inl)) *
            (star (ψ₂ (s ∘ Sum.inr)) * ψ₂' (s ∘ Sum.inr)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Pi.star_apply, tensorSum, star_mul']
          ring
    _ = ∑ p : (ι₁ → F2) × (ι₂ → F2),
          (star (ψ₁ p.1) * ψ₁' p.1) * (star (ψ₂ p.2) * ψ₂' p.2) :=
          Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι₁ ι₂ F2) _ _ fun _ => rfl
    _ = ∑ x : ι₁ → F2, ∑ y : ι₂ → F2,
          (star (ψ₁ x) * ψ₁' x) * (star (ψ₂ y) * ψ₂' y) :=
          Fintype.sum_prod_type _
    _ = (star ψ₁ ⬝ᵥ ψ₁') * (star ψ₂ ⬝ᵥ ψ₂') := by
          rw [← Finset.sum_mul_sum]
          rfl

theorem tensorSum_sub_left (ψ₁ ψ₁' : (ι₁ → F2) → ℂ) (ψ₂ : (ι₂ → F2) → ℂ) :
    tensorSum (ψ₁ - ψ₁') ψ₂ = tensorSum ψ₁ ψ₂ - tensorSum ψ₁' ψ₂ := by
  ext s; simp [tensorSum, sub_mul]

theorem tensorSum_zero_left (ψ₂ : (ι₂ → F2) → ℂ) : tensorSum (0 : (ι₁ → F2) → ℂ) ψ₂ = 0 := by
  ext s; simp [tensorSum]

theorem tensorSum_zero_right (ψ₁ : (ι₁ → F2) → ℂ) : tensorSum ψ₁ (0 : (ι₂ → F2) → ℂ) = 0 := by
  ext s; simp [tensorSum]
