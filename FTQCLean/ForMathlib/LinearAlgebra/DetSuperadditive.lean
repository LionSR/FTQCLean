/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetMonotone

/-!
# Superadditivity of the determinant on positive semidefinite matrices

* `one_add_prod_le_prod_one_add` : `1 + ∏ aᵢ ≤ ∏ (1 + aᵢ)` for `aᵢ ≥ 0`.
* `det_one_add_eq_prod` : `det (1 + Q) = ∏ (1 + λᵢ)` for Hermitian `Q` with eigenvalues `λᵢ`.
* `one_add_det_le_det_one_add` : `1 + det Q ≤ det (1 + Q)` for positive semidefinite `Q`.
* `det_add_le_det_add` : `det A + det B ≤ det (A + B)` for positive semidefinite `A, B`
  (the weak form of Minkowski's determinant inequality). If `A` is positive definite, write
  `A = C Cᵀ` and `A + B = C (1 + Q) Cᵀ` with `Q = C⁻¹ B C⁻ᵀ`.
-/

open Matrix Finset

namespace DetSuperadditive

/-- `1 + ∏ aᵢ ≤ ∏ (1 + aᵢ)` for nonnegative `aᵢ` over a nonempty index set. -/
theorem one_add_prod_le_prod_one_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∏ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    rw [prod_cons, prod_cons]
    have hj0 := ha j (mem_cons_self j s)
    have ih' := ih fun i hi => ha i (mem_cons_of_mem hi)
    have hp : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i hi => ha i (mem_cons_of_mem hi)
    nlinarith

/-- `det (1 + Q) = ∏ (1 + λᵢ)` for a real symmetric `Q`. -/
theorem det_one_add_eq_prod {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) : (1 + Q).det = ∏ i, (1 + hQ.eigenvalues i) := by
  set U := hQ.eigenvectorUnitary
  have hs := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have h1 : 1 + Q = (U : Matrix n n ℝ) *
      diagonal (fun i => 1 + hQ.eigenvalues i) * star (U : Matrix n n ℝ) := by
    have hd : diagonal (fun i => 1 + hQ.eigenvalues i) =
        1 + diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      rw [← diagonal_one, diagonal_add]
      rfl
    rw [hd, mul_add, add_mul, mul_one, hU, ← hs]
  rw [h1, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.star_mul_self_of_mem U.property, det_one, one_mul]

/-- `1 + det Q ≤ det (1 + Q)` for positive semidefinite `Q` (of positive size). -/
theorem one_add_det_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : 1 + Q.det ≤ (1 + Q).det := by
  rw [det_one_add_eq_prod hQ.isHermitian, hQ.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact one_add_prod_le_prod_one_add univ_nonempty fun i _ => hQ.eigenvalues_nonneg i

theorem det_add_of_posDef {k : ℕ} [NeZero k] {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (hB : B.PosSemidef) : A.det + B.det ≤ (A + B).det := by
  obtain ⟨C, -, -, hC⟩ := Cholesky.exists_cholesky hA
  have hdetA : A.det = C.det * C.det := by
    rw [← hC, det_mul, det_transpose]
  have hCdet : C.det ≠ 0 := by
    intro h
    have := hA.det_pos
    rw [hdetA, h, zero_mul] at this
    exact lt_irrefl _ this
  have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hCdet)
  set Q := C⁻¹ * B * (C⁻¹)ᵀ
  have hQ : Q.PosSemidef := by
    have := hB.mul_mul_conjTranspose_same C⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h1 : C * Q * Cᵀ = B := by
    simp only [Q, ← mul_assoc, hCinv, one_mul]
    rw [mul_assoc, ← transpose_mul, hCinv, transpose_one, mul_one]
  have hT : A + B = C * (1 + Q) * Cᵀ := by
    rw [mul_add, add_mul, mul_one, hC, h1]
  have hdetB : B.det = C.det * C.det * Q.det := by
    rw [← h1, det_mul, det_mul, det_transpose]
    ring
  rw [hT, det_mul, det_mul, det_transpose, hdetB, hdetA]
  have := one_add_det_le_det_one_add hQ
  have hpos : 0 < C.det * C.det := by rw [← hdetA]; exact hA.det_pos
  nlinarith

/-- **Superadditivity of the determinant**: `det A + det B ≤ det (A + B)` for positive
semidefinite `A, B` of positive size. -/
theorem det_add_le_det_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det + B.det ≤ (A + B).det := by
  let e := (Fintype.equivFin n).symm
  have : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  have key : ∀ {A B : Matrix n n ℝ}, A.PosDef → B.PosSemidef → A.det + B.det ≤ (A + B).det := by
    intro A B hA hB
    have h := det_add_of_posDef (hA.submatrix e.injective) (hB.submatrix e)
    have hs : A.submatrix e e + B.submatrix e e = (A + B).submatrix e e := rfl
    rwa [hs, det_submatrix_equiv_self, det_submatrix_equiv_self,
      det_submatrix_equiv_self] at h
  by_cases hA0 : A.det = 0
  · by_cases hB0 : B.det = 0
    · rw [hA0, hB0, add_zero]
      exact (hA.add hB).det_nonneg
    · have := key (hB.posDef_iff_det_ne_zero.2 hB0) hA
      rwa [add_comm B.det, add_comm B] at this
  · exact key (hA.posDef_iff_det_ne_zero.2 hA0) hB

end DetSuperadditive
