/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.Cholesky

/-!
# The QR decomposition

A real `m × n` matrix `A` with linearly independent columns (`A.mulVec` injective) factors as
`A = Q R`, with `Qᵀ Q = 1` (orthonormal columns) and `R` an upper triangular `n × n` matrix with
positive diagonal; the factorisation is unique.

* `QR.exists_qr` : existence. `Aᵀ A` is positive definite, so it has a Cholesky factor
  `Aᵀ A = C Cᵀ`. Put `R = Cᵀ` and `Q = A R⁻¹`; then `Qᵀ Q = R⁻ᵀ (Rᵀ R) R⁻¹ = 1`.
* `QR.qr_unique` : uniqueness. From `A = Q R` we get `Aᵀ A = Rᵀ R`, so `Rᵀ` is the Cholesky factor
  of `Aᵀ A`, which is unique (`Cholesky.cholesky_unique`); then `Q = A R⁻¹`.
* `QR.normal_equations_iff` : the normal equations `Aᵀ A x = Aᵀ b` are equivalent to the
  triangular system `R x = Qᵀ b`.
* `QR.sq_diag_le` : `R_{jj}² ≤ ‖a_j‖²` for the `j`-th column `a_j` of `A`, which gives
  `|det A| ≤ ∏ ‖a_j‖` for square `A` (`QR.det_sq_eq`, `QR.det_sq_le`; Hadamard's inequality).
-/

open Matrix Finset

namespace QR

variable {m n : Type*} [Fintype m] [Fintype n] [LinearOrder n] [DecidableEq n]

lemma isUnit_det_of_diag {R : Matrix n n ℝ} (hR : R.IsUpperTriangular)
    (hp : ∀ i, 0 < R i i) : IsUnit R.det := by
  rw [det_of_isUpperTriangular hR]
  exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (hp i).ne')

omit [LinearOrder n] in
lemma transpose_mul_eq {Q : Matrix m n ℝ} {R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * R)ᵀ * (Q * R) = Rᵀ * R := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- **Existence of the QR decomposition.** -/
theorem exists_qr [LocallyFiniteOrderBot n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    ∃ (Q : Matrix m n ℝ) (R : Matrix n n ℝ), Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧
      (∀ i, 0 < R i i) ∧ A = Q * R := by
  have hS : (Aᵀ * A).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A hA
  obtain ⟨C, hC, hp, hCS⟩ := Cholesky.exists_cholesky hS
  have hR : Cᵀ.IsUpperTriangular := hC.transpose
  have hpR : ∀ i, 0 < Cᵀ i i := fun i => by rw [transpose_apply]; exact hp i
  have hu := isUnit_det_of_diag hR hpR
  have hu' : IsUnit C.det := by rwa [det_transpose] at hu
  refine ⟨A * (Cᵀ)⁻¹, Cᵀ, ?_, hR, hpR, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ← hCS,
      transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul C hu',
      Matrix.one_mul, mul_nonsing_inv _ hu]
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]

/-- **Uniqueness of the QR decomposition.** -/
theorem qr_unique {Q₁ Q₂ : Matrix m n ℝ} {R₁ R₂ : Matrix n n ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ᵀ * Q₂ = 1) (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hp₁ : ∀ i, 0 < R₁ i i) (hp₂ : ∀ i, 0 < R₂ i i) (h : Q₁ * R₁ = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hRR : R₁ᵀ * R₁ᵀᵀ = R₂ᵀ * R₂ᵀᵀ := by
    rw [transpose_transpose, transpose_transpose, ← transpose_mul_eq hQ₁, h,
      transpose_mul_eq hQ₂]
  have hR : R₁ = R₂ := by
    have := Cholesky.cholesky_unique hR₁.transpose hR₂.transpose
      (fun i => by rw [transpose_apply]; exact hp₁ i)
      (fun i => by rw [transpose_apply]; exact hp₂ i) hRR
    simpa using congrArg transpose this
  refine ⟨?_, hR⟩
  subst hR
  have hu := isUnit_det_of_diag hR₁ hp₁
  calc Q₁ = Q₁ * R₁ * R₁⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = Q₂ * R₁ * R₁⁻¹ := by rw [h]
    _ = Q₂ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

/-- **Least squares via QR.** The normal equations `Aᵀ A x = Aᵀ b` for `A = Q R` are equivalent
to the triangular system `R x = Qᵀ b`. -/
theorem normal_equations_iff {Q : Matrix m n ℝ} {R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1)
    (hR : R.IsUpperTriangular) (hp : ∀ i, 0 < R i i) (x : n → ℝ) (b : m → ℝ) :
    ((Q * R)ᵀ * (Q * R)) *ᵥ x = (Q * R)ᵀ *ᵥ b ↔ R *ᵥ x = Qᵀ *ᵥ b := by
  rw [transpose_mul_eq hQ, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  have hu : IsUnit Rᵀ.det := by rw [det_transpose]; exact isUnit_det_of_diag hR hp
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun v => Rᵀ⁻¹ *ᵥ v) h
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hu] using this

omit [LinearOrder n] in
/-- The squared norm of the `j`-th column of `Q R` is the squared norm of the `j`-th column
of `R`. -/
theorem col_norm_sq {Q : Matrix m n ℝ} {R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (j : n) :
    ∑ i, (Q * R) i j ^ 2 = ∑ k, R k j ^ 2 := by
  have h := congrFun (congrFun (transpose_mul_eq (R := R) hQ) j) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [transpose_apply, ← sq] at h
  exact h

omit [LinearOrder n] in
/-- The diagonal of `R` is bounded by the column norms of `A = Q R`. -/
theorem sq_diag_le {Q : Matrix m n ℝ} {R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (j : n) :
    R j j ^ 2 ≤ ∑ i, (Q * R) i j ^ 2 := by
  rw [col_norm_sq hQ]
  exact single_le_sum (f := fun k => R k j ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)

/-- For square `A = Q R`, `(det A)² = ∏ R_{jj}²`. -/
theorem det_sq_eq {Q R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (hR : R.IsUpperTriangular) :
    (Q * R).det ^ 2 = ∏ j, R j j ^ 2 := by
  have h1 : Q.det ^ 2 = 1 := by
    have := congrArg det hQ
    rw [det_mul, det_transpose, det_one] at this
    rw [sq, this]
  rw [det_mul, mul_pow, h1, one_mul, det_of_isUpperTriangular hR, prod_pow]

/-- **Hadamard's inequality** from the QR decomposition: `(det A)² ≤ ∏ⱼ ‖a_j‖²`. -/
theorem det_sq_le {Q R : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (hR : R.IsUpperTriangular) :
    (Q * R).det ^ 2 ≤ ∏ j, ∑ i, (Q * R) i j ^ 2 := by
  rw [det_sq_eq hQ hR]
  exact prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => sq_diag_le hQ j

/-- **Hadamard's inequality** for every real square matrix. -/
theorem det_sq_le_prod [LocallyFiniteOrderBot n] (A : Matrix n n ℝ) :
    A.det ^ 2 ≤ ∏ j, ∑ i, A i j ^ 2 := by
  by_cases hA : Function.Injective A.mulVec
  · obtain ⟨Q, R, hQ, hR, -, rfl⟩ := exists_qr hA
    exact det_sq_le hQ hR
  · have : A.det = 0 := by
      by_contra h
      exact hA (mulVec_injective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)))
    rw [this, sq, zero_mul]
    exact prod_nonneg fun j _ => sum_nonneg fun i _ => sq_nonneg _

end QR
