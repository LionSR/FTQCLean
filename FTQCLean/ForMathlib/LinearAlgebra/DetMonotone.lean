/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import FTQCLean.ForMathlib.LinearAlgebra.Cholesky

/-!
# Monotonicity of the determinant and Fischer's inequality

* `one_le_det_one_add` : `det (1 + Q) ≥ 1` for positive semidefinite `Q`. Every eigenvalue
  `λ` of `1 + Q`, with eigenvector `v`, satisfies `λ ‖v‖² = ‖v‖² + vᵀ Q v ≥ ‖v‖²`.
* `det_le_det` : the determinant is monotone in the Loewner order on positive definite
  matrices, `0 < S ≤ T ⇒ det S ≤ det T`. Write `S = C Cᵀ` (Cholesky) and
  `T = C (1 + Q) Cᵀ` with `Q = C⁻¹ (T - S) C⁻ᵀ ⪰ 0`.
* `det_fromBlocks_le` : **Fischer's inequality**
  `det [[B, C], [Cᴴ, D]] ≤ det B · det D` for positive definite block matrices. The Schur
  complement `S = D - Cᴴ B⁻¹ C` is positive definite and `S ≤ D`.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Corollary 7.7.4 and Theorem 7.8.5.
-/

open Matrix

namespace DetMono

/-- `det (1 + Q) ≥ 1` for positive semidefinite `Q`. -/
theorem one_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) : 1 ≤ (1 + Q).det := by
  have hH : (1 + Q).IsHermitian := isHermitian_one.add hQ.isHermitian
  have hev : ∀ i, 1 ≤ hH.eigenvalues i := by
    intro i
    set v : n → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv := hH.mulVec_eigenvectorBasis i
    have hv0 : v ≠ 0 := by
      intro h
      apply hH.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h j
    have hpos : 0 < v ⬝ᵥ v := by
      have := dotProduct_self_star_pos_iff.mpr hv0
      rwa [star_trivial] at this
    have hQv : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
      have := hQ.dotProduct_mulVec_nonneg v
      rwa [star_trivial] at this
    have e1 : v ⬝ᵥ ((1 + Q) *ᵥ v) = hH.eigenvalues i * (v ⬝ᵥ v) := by
      rw [hv, dotProduct_smul, smul_eq_mul]
    have e2 : v ⬝ᵥ ((1 + Q) *ᵥ v) = v ⬝ᵥ v + v ⬝ᵥ (Q *ᵥ v) := by
      rw [add_mulVec, one_mulVec, dotProduct_add]
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [hH.det_eq_prod_eigenvalues]
  exact Finset.one_le_prod₀ fun i _ => hev i

theorem det_le_det_fin {k : ℕ} {S T : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hST : (T - S).PosSemidef) : S.det ≤ T.det := by
  obtain ⟨C, -, -, hC⟩ := Cholesky.exists_cholesky hS
  have hdetS : S.det = C.det * C.det := by
    rw [← hC, det_mul, det_transpose]
  have hCdet : C.det ≠ 0 := by
    intro h
    have := hS.det_pos
    rw [hdetS, h, zero_mul] at this
    exact lt_irrefl _ this
  have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hCdet)
  set Q := C⁻¹ * (T - S) * (C⁻¹)ᵀ
  have hQ : Q.PosSemidef := by
    have := hST.mul_mul_conjTranspose_same C⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hT : T = C * (1 + Q) * Cᵀ := by
    have h1 : C * Q * Cᵀ = T - S := by
      simp only [Q, ← mul_assoc, hCinv, one_mul]
      rw [mul_assoc, ← transpose_mul, hCinv, transpose_one, mul_one]
    rw [mul_add, add_mul, mul_one, hC, h1]
    abel
  rw [hT, det_mul, det_mul, det_transpose]
  have := one_le_det_one_add hQ
  have hpos := hS.det_pos
  rw [hdetS] at hpos ⊢
  nlinarith

/-- **Monotonicity of the determinant**: if `S` is positive definite and `T - S` is positive
semidefinite, then `det S ≤ det T`. -/
theorem det_le_det {n : Type*} [Fintype n] [DecidableEq n] {S T : Matrix n n ℝ} (hS : S.PosDef)
    (hST : (T - S).PosSemidef) : S.det ≤ T.det := by
  let e := (Fintype.equivFin n).symm
  have h := det_le_det_fin (hS.submatrix e.injective)
    (show (T.submatrix e e - S.submatrix e e).PosSemidef from hST.submatrix e)
  rwa [det_submatrix_equiv_self, det_submatrix_equiv_self] at h

/-- **Fischer's inequality**: for a positive definite block matrix,
`det [[B, C], [Cᴴ, D]] ≤ det B · det D`. -/
theorem det_fromBlocks_le {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {B : Matrix m m ℝ} {C : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hM : (fromBlocks B C Cᴴ D).PosDef) :
    (fromBlocks B C Cᴴ D).det ≤ B.det * D.det := by
  have hB : B.PosDef := by
    have := hM.submatrix (Sum.inl_injective (α := m) (β := k))
    have e : (fromBlocks B C Cᴴ D).submatrix Sum.inl Sum.inl = B := by ext i j; rfl
    rwa [e] at this
  have hD : D.PosDef := by
    have := hM.submatrix (Sum.inr_injective (α := m) (β := k))
    have e : (fromBlocks B C Cᴴ D).submatrix Sum.inr Sum.inr = D := by ext i j; rfl
    rwa [e] at this
  let _ : Invertible B :=
    ((isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB.det_pos.ne')).invertible
  have hschur : (fromBlocks B C Cᴴ D).det = B.det * (D - Cᴴ * B⁻¹ * C).det := by
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hSpsd : (D - Cᴴ * B⁻¹ * C).PosSemidef := (PosDef.fromBlocks₁₁ C D hB).1 hM.posSemidef
  have hSpd : (D - Cᴴ * B⁻¹ * C).PosDef := by
    refine hSpsd.posDef_iff_det_ne_zero.2 fun h0 => ?_
    have := hM.det_pos
    rw [hschur, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hle : (D - Cᴴ * B⁻¹ * C).det ≤ D.det := by
    refine det_le_det hSpd ?_
    rw [sub_sub_cancel]
    exact hB.inv.posSemidef.conjTranspose_mul_mul_same C
  rw [hschur]
  exact mul_le_mul_of_nonneg_left hle hB.det_pos.le

end DetMono
