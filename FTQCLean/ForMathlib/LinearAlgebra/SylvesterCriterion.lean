/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real

/-!
# Sylvester's criterion

**Theorem** (`SylvesterCriterion.posDef_iff_det_pos`). A real symmetric `n × n` matrix is positive
definite if and only if all its leading principal minors are positive.

**Proof.** Leading principal submatrices of a positive definite matrix are positive definite, so
their determinants are positive. Conversely, by induction write
`A = [[B, b], [bᵀ, c]]` with `B` the leading `n × n` block. By induction `B` is positive
definite, hence invertible, and `det A = det B · s` with `s = c - bᵀ B⁻¹ b` the Schur complement
(`Matrix.det_fromBlocks₁₁`). So `s ≥ 0`, and `A` is positive semidefinite by the Schur
complement criterion (`posSemidef_of_det_nonneg`); being nonsingular, it is positive definite.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.2.5.
-/

open Matrix

namespace SylvesterCriterion

/-- The leading principal `k × k` submatrix. -/
def lead {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Leading minors of a positive definite matrix are positive. -/
theorem det_lead_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {k : ℕ}
    (hk : k ≤ n) : 0 < (lead A hk).det :=
  (hA.submatrix (Fin.castLE_injective hk)).det_pos

/-- A `1 × 1` real matrix with positive entry is positive semidefinite. -/
lemma posSemidef_fin_one {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : 0 ≤ S 0 0) : S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  · simp only [dotProduct, mulVec, Fin.sum_univ_one, star_trivial]
    rw [Subsingleton.elim (0 : Fin 1) 0]
    nlinarith [mul_self_nonneg (x 0)]

/-- A real symmetric matrix whose leading `n × n` block is positive definite and whose
determinant is nonnegative is positive semidefinite. -/
theorem posSemidef_of_det_nonneg {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (hlead : (A.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (hdet : 0 ≤ A.det) : A.PosSemidef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  set M := A.submatrix e e with hMdef
  have hM : M.IsHermitian := hA.submatrix e
  set B := M.toBlocks₁₁
  set C := M.toBlocks₁₂
  set D := M.toBlocks₂₂
  have hB : B = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    rfl
  have hBpd : B.PosDef := by rw [hB]; exact hlead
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
  have hS : 0 ≤ (D - Cᴴ * B⁻¹ * C) 0 0 := by
    rw [hdetM, det_fin_one] at hschur
    have hBpos := hBpd.det_pos
    by_contra hlt
    push Not at hlt
    have := mul_neg_of_pos_of_neg hBpos hlt
    linarith
  have hpsd : M.PosSemidef := by
    rw [hMblocks]
    exact (PosDef.fromBlocks₁₁ C D hBpd).2 (posSemidef_fin_one hS)
  have := hpsd.submatrix e.symm
  simpa [M] using this

/-- **Sylvester's criterion**, the hard direction. -/
theorem posDef_of_det_lead_pos : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.IsHermitian →
    (∀ k (hk : k ≤ n), 0 < (lead A hk).det) → A.PosDef
  | 0, A, hA, _ => ⟨hA, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  | n + 1, A, hA, hdet => by
    have hlead : (A.submatrix Fin.castSucc Fin.castSucc).PosDef :=
      posDef_of_det_lead_pos (hA.submatrix _) fun k hk => hdet k (hk.trans (Nat.le_succ n))
    have hAdet : 0 < A.det := hdet (n + 1) le_rfl
    exact (posSemidef_of_det_nonneg hA hlead hAdet.le).posDef_iff_det_ne_zero.2 hAdet.ne'

/-- **Sylvester's criterion.** A real symmetric matrix is positive definite iff all its leading
principal minors are positive. -/
theorem posDef_iff_det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ k (hk : k ≤ n), 0 < (lead A hk).det :=
  ⟨fun h _ hk => det_lead_pos h hk, posDef_of_det_lead_pos hA⟩

end SylvesterCriterion
