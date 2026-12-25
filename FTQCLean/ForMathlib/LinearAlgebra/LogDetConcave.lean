/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetSuperadditive
import Mathlib.Analysis.MeanInequalities

/-!
# Log-concavity of the determinant

For positive semidefinite real matrices `A, B` and `t ∈ [0, 1]`,
`det A ^ t * det B ^ (1 - t) ≤ det (t • A + (1 - t) • B)`,
i.e. `log det` is concave on the positive definite cone (Ky Fan's inequality).

* `det_smul_one_add_smul` : `det (c • 1 + d • Q) = ∏ (c + d λᵢ)` for Hermitian `Q`;
* `rpow_le_det_convex_one` : `det Q ^ (1 - t) ≤ det (t • 1 + (1 - t) • Q)` for `Q ⪰ 0`,
  by the weighted AM–GM inequality `λ ^ (1 - t) ≤ t + (1 - t) λ` on each eigenvalue;
* `det_rpow_mul_le` : the general statement, reduced to `A = 1` by Cholesky.
-/

open Matrix Finset Real

namespace LogDetConcave

/-- `det (c • 1 + d • Q) = ∏ (c + d λᵢ)` for a real symmetric `Q`. -/
theorem det_smul_one_add_smul {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (c d : ℝ) :
    (c • (1 : Matrix n n ℝ) + d • Q).det = ∏ i, (c + d * hQ.eigenvalues i) := by
  set U := hQ.eigenvectorUnitary
  have hs := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have h1 : c • (1 : Matrix n n ℝ) + d • Q = (U : Matrix n n ℝ) *
      diagonal (fun i => c + d * hQ.eigenvalues i) * star (U : Matrix n n ℝ) := by
    have hd : diagonal (fun i => c + d * hQ.eigenvalues i) =
        c • (1 : Matrix n n ℝ) + d • diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU, mul_smul_comm,
      smul_mul_assoc, ← hs]
  rw [h1, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.star_mul_self_of_mem U.property, det_one, one_mul]

/-- The case `A = 1`: `det Q ^ (1 - t) ≤ det (t • 1 + (1 - t) • Q)`. -/
theorem rpow_le_det_convex_one {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Q.det ^ (1 - t) ≤ (t • (1 : Matrix n n ℝ) + (1 - t) • Q).det := by
  rw [det_smul_one_add_smul hQ.isHermitian, hQ.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← finsetProd_rpow _ _ (fun i _ => hQ.eigenvalues_nonneg i)]
  refine prod_le_prod₀ (fun i _ => rpow_nonneg (hQ.eigenvalues_nonneg i) _) fun i _ => ?_
  have := geom_mean_le_arith_mean2_weighted ht0 (by linarith : 0 ≤ 1 - t) zero_le_one
    (hQ.eigenvalues_nonneg i) (by ring : t + (1 - t) = 1)
  rwa [one_rpow, one_mul, mul_one] at this

/-- Log-concavity on `Fin k` when `A` is positive definite. -/
theorem det_rpow_mul_le_of_posDef {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.det ^ t * B.det ^ (1 - t) ≤ (t • A + (1 - t) • B).det := by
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
  have hT : t • A + (1 - t) • B = C * (t • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - t) • Q) * Cᵀ := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hC, mul_smul_comm,
      smul_mul_assoc, h1]
  have hdetB : B.det = C.det * C.det * Q.det := by
    rw [← h1, det_mul, det_mul, det_transpose]
    ring
  have hD : 0 < C.det * C.det := by rw [← hdetA]; exact hA.det_pos
  have hdetT : (t • A + (1 - t) • B).det =
      C.det * C.det * (t • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - t) • Q).det := by
    rw [hT, det_mul, det_mul, det_transpose]
    ring
  rw [hdetT, hdetB, hdetA, mul_rpow hD.le hQ.det_nonneg, ← mul_assoc,
    ← rpow_add hD, add_sub_cancel, rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_det_convex_one hQ ht0 ht1) hD.le

/-- **Log-concavity of the determinant** (Ky Fan): for positive semidefinite `A, B` and
`t ∈ [0, 1]`, `det A ^ t * det B ^ (1 - t) ≤ det (t • A + (1 - t) • B)`. -/
theorem det_rpow_mul_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.det ^ t * B.det ^ (1 - t) ≤ (t • A + (1 - t) • B).det := by
  have hsum : (t • A + (1 - t) • B).PosSemidef :=
    (hA.smul ht0).add (hB.smul (by linarith))
  by_cases hA0 : A.det = 0
  · rcases ht0.lt_or_eq with ht | ht
    · rw [hA0, zero_rpow ht.ne', zero_mul]
      exact hsum.det_nonneg
    · subst ht
      simp
  · let e := (Fintype.equivFin n).symm
    have h := det_rpow_mul_le_of_posDef ((hA.posDef_iff_det_ne_zero.2 hA0).submatrix e.injective)
      (hB.submatrix e) ht0 ht1
    have hs : t • A.submatrix e e + (1 - t) • B.submatrix e e =
        (t • A + (1 - t) • B).submatrix e e := rfl
    rwa [hs, det_submatrix_equiv_self, det_submatrix_equiv_self,
      det_submatrix_equiv_self] at h

end LogDetConcave
