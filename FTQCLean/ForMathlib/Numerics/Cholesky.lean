/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real
import FTQCLean.ForMathlib.Numerics.LUUnique

/-!
# The Cholesky decomposition

Every real positive definite matrix `S` factors uniquely as `S = C Cᵀ` with `C` lower
triangular with positive diagonal.

* `exists_cholesky` : existence. We take Mathlib's `LDLᵀ` decomposition, put
  `C₀ = L √D`, and flip the signs of the columns of `C₀` so that its diagonal is positive.
* `cholesky_unique` : uniqueness. `C = (C diag(C)⁻¹)(diag(C) Cᵀ)` is an `LU` factorisation,
  which is unique (`LUUnique.lu_unique`), and `(diag(C) Cᵀ)ᵢᵢ = Cᵢᵢ²`.
-/

open Matrix

namespace Cholesky

variable {n : Type*} [Fintype n] [LinearOrder n] [LocallyFiniteOrderBot n]

omit [LocallyFiniteOrderBot n] in
lemma lower_mul_diagonal {M : Matrix n n ℝ} (hM : M.IsLowerTriangular) (d : n → ℝ) :
    (M * diagonal d).IsLowerTriangular :=
  hM.mul (blockTriangular_diagonal d)

/-- **Existence of the Cholesky factor.** -/
theorem exists_cholesky {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ C : Matrix n n ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧ C * Cᵀ = S := by
  set L := LDL.lower hS
  set d := LDL.diagEntries hS
  have hLDL : L * diagonal d * Lᵀ = S := by
    have := LDL.lower_conj_diag hS
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hd : ∀ i, 0 < d i := by
    have hD : (LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ).PosDef := by
      refine hS.mul_mul_conjTranspose_same ?_
      exact vecMul_injective_iff_isUnit.mpr (isUnit_of_invertible _)
    rw [← LDL.diag_eq_lowerInv_conj, LDL.diag] at hD
    exact posDef_diagonal_iff.mp hD
  set C₀ := L * diagonal fun i => √(d i) with hC₀
  have hC₀low : C₀.IsLowerTriangular := lower_mul_diagonal (LDL.isLowerTriangular_lower hS) _
  have hC₀S : C₀ * C₀ᵀ = S := by
    rw [hC₀, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc, ← hLDL]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hd i).le
  have hC₀ne : ∀ i, C₀ i i ≠ 0 := by
    have hdet : C₀.det ≠ 0 := by
      intro h0
      have := congrArg det hC₀S
      rw [det_mul, det_transpose, h0, zero_mul] at this
      exact hS.det_pos.ne' this.symm
    rw [det_of_isLowerTriangular _ hC₀low] at hdet
    exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  set s : n → ℝ := fun i => if 0 < C₀ i i then 1 else -1 with hs
  have hss : ∀ i, s i * s i = 1 := fun i => by simp only [hs]; split_ifs <;> norm_num
  refine ⟨C₀ * diagonal s, lower_mul_diagonal hC₀low s, fun i => ?_, ?_⟩
  · rw [mul_diagonal]
    simp only [hs]
    split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (not_lt.mp h) (hC₀ne i); linarith
  · rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      diagonal_mul_diagonal]
    have : (diagonal fun i => s i * s i) = 1 := by
      rw [← diagonal_one]; congr 1; funext i; exact hss i
    rw [this, Matrix.one_mul, hC₀S]

omit [LocallyFiniteOrderBot n] in
/-- **Uniqueness of the Cholesky factor.** -/
theorem cholesky_unique {C₁ C₂ : Matrix n n ℝ} (h₁ : C₁.IsLowerTriangular)
    (h₂ : C₂.IsLowerTriangular) (p₁ : ∀ i, 0 < C₁ i i) (p₂ : ∀ i, 0 < C₂ i i)
    (h : C₁ * C₁ᵀ = C₂ * C₂ᵀ) : C₁ = C₂ := by
  have key : ∀ (C : Matrix n n ℝ), (∀ i, 0 < C i i) →
      C * diagonal (fun i => (C i i)⁻¹) * (diagonal (fun i => C i i) * Cᵀ) = C * Cᵀ := by
    intro C hC
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (diagonal fun i => (C i i)⁻¹ * C i i) = 1 := by
      rw [← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hC i).ne'
    rw [this, Matrix.one_mul]
  have hUL : ∀ (C : Matrix n n ℝ), C.IsLowerTriangular → (∀ i, 0 < C i i) →
      LUUnique.IsUnitLower (C * diagonal (fun i => (C i i)⁻¹)) := fun C hC hp =>
    ⟨lower_mul_diagonal hC _, fun i => by rw [mul_diagonal]; exact mul_inv_cancel₀ (hp i).ne'⟩
  have hUU : ∀ (C : Matrix n n ℝ), C.IsLowerTriangular →
      (diagonal (fun i => C i i) * Cᵀ).IsUpperTriangular := fun C hC =>
    (blockTriangular_diagonal _).mul hC.transpose
  have hUdiag : ∀ (C : Matrix n n ℝ) i, (diagonal (fun i => C i i) * Cᵀ) i i = C i i * C i i :=
    fun C i => by rw [diagonal_mul, transpose_apply]
  have hdet : (diagonal (fun i => C₁ i i) * C₁ᵀ).det ≠ 0 := by
    rw [det_of_isUpperTriangular (hUU C₁ h₁)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [hUdiag]; exact (mul_pos (p₁ i) (p₁ i)).ne'
  obtain ⟨hL, hU⟩ := LUUnique.lu_unique (hUL C₁ h₁ p₁) (hUL C₂ h₂ p₂) (hUU C₁ h₁) (hUU C₂ h₂)
    hdet (by rw [key C₁ p₁, key C₂ p₂, h])
  have hdiag : ∀ i, C₁ i i = C₂ i i := by
    intro i
    have := congrFun (congrFun hU i) i
    rw [hUdiag, hUdiag] at this
    nlinarith [p₁ i, p₂ i]
  have hrec : ∀ (C : Matrix n n ℝ), (∀ i, 0 < C i i) →
      C * diagonal (fun i => (C i i)⁻¹) * diagonal (fun i => C i i) = C := by
    intro C hC
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (diagonal fun i => (C i i)⁻¹ * C i i) = 1 := by
      rw [← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hC i).ne'
    rw [this, Matrix.mul_one]
  rw [← hrec C₁ p₁, ← hrec C₂ p₂, hL]
  congr 2
  funext i
  exact hdiag i

end Cholesky
