/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real

/-!
# Hadamard's inequality for positive semidefinite matrices

**Theorem** (`HadamardPSD.det_le_prod_diag`). For a real positive semidefinite `n × n` matrix `A`,
`det A ≤ ∏ᵢ Aᵢᵢ`.

**Proof.** If `A` is singular, `det A = 0 ≤ ∏ Aᵢᵢ` since the diagonal is nonnegative. Otherwise `A`
is positive definite. Split off the last coordinate, `A = [[B, c], [cᵀ, d]]`. Then
`det A = det B · (d - cᵀ B⁻¹ c)` (Schur complement), `B` is positive definite, and
`cᵀ B⁻¹ c ≥ 0`, so `det A ≤ det B · d`; conclude by induction.

The step `det A ≤ det B · d` is the `1 × 1` case of Fischer's inequality
(`det_le_det_mul_last`).

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.8.1.
-/

open Matrix

namespace HadamardPSD

/-- Fischer's inequality with a `1 × 1` lower block: for positive definite `A` of size `n + 1`,
`det A ≤ det A' · Aₙₙ`, where `A'` is the leading `n × n` block. -/
theorem det_le_det_mul_last {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef) :
    A.det ≤ (A.submatrix Fin.castSucc Fin.castSucc).det * A (Fin.last n) (Fin.last n) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  set M := A.submatrix e e with hMdef
  have hM : M.IsHermitian := hA.isHermitian.submatrix e
  set B := M.toBlocks₁₁
  set C := M.toBlocks₁₂
  set D := M.toBlocks₂₂
  have hB : B = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    rfl
  have hBpd : B.PosDef := by
    rw [hB]; exact hA.submatrix (Fin.castSucc_injective n)
  have hC : M.toBlocks₂₁ = Cᴴ := by
    ext i j
    have := hM.apply (Sum.inr i) (Sum.inl j)
    simp only [toBlocks₂₁, toBlocks₁₂, conjTranspose_apply, of_apply, C] at this ⊢
    exact this.symm
  have hMblocks : M = fromBlocks B C Cᴴ D := by
    rw [← hC]; exact (fromBlocks_toBlocks M).symm
  have hdetB : B.det ≠ 0 := (hBpd.det_pos).ne'
  let _ : Invertible B := ((isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hdetB)).invertible
  have hdetM : M.det = A.det := det_submatrix_equiv_self e A
  have hschur : M.det = B.det * (D - Cᴴ * B⁻¹ * C).det := by
    rw [hMblocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hq : 0 ≤ (Cᴴ * B⁻¹ * C) 0 0 :=
    (hBpd.inv.posSemidef.conjTranspose_mul_mul_same C).diag_nonneg
  have hD : D 0 0 = A (Fin.last n) (Fin.last n) := rfl
  rw [← hdetM, hschur, det_fin_one, ← hB, ← hD, Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) hBpd.det_pos.le

/-- **Hadamard's inequality** for positive definite matrices. -/
theorem det_le_prod_diag_of_posDef :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → A.det ≤ ∏ i, A i i
  | 0, A, _ => by simp
  | n + 1, A, hA => by
    have h1 := det_le_det_mul_last hA
    have h2 := det_le_prod_diag_of_posDef (hA.submatrix (Fin.castSucc_injective n))
    rw [Fin.prod_univ_castSucc]
    calc A.det ≤ (A.submatrix Fin.castSucc Fin.castSucc).det * A (Fin.last n) (Fin.last n) := h1
      _ ≤ (∏ i : Fin n, A i.castSucc i.castSucc) * A (Fin.last n) (Fin.last n) :=
        mul_le_mul_of_nonneg_right h2 (hA.posSemidef.diag_nonneg)

/-- **Hadamard's inequality**: the determinant of a positive semidefinite matrix is at most the
product of its diagonal entries. -/
theorem det_le_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  by_cases h : A.det = 0
  · rw [h]
    exact Finset.prod_nonneg fun i _ => hA.diag_nonneg
  · exact det_le_prod_diag_of_posDef (hA.posDef_iff_det_ne_zero.2 h)

/-- Hadamard's inequality for Gram matrices: `det (Mᵀ M) ≤ ∏ⱼ ‖column j‖²`. -/
theorem det_gram_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Mᵀ * M).det ≤ ∏ j, ∑ i, M i j ^ 2 := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self M
    simpa using this
  refine (det_le_prod_diag hpsd).trans_eq ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, sq]

end HadamardPSD
