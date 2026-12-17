/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Order.Star.Real

/-!
# Oppenheim's inequality

**Theorem** (`Oppenheim.det_mul_prod_le_det_hadamard`). For real positive semidefinite `A, B`,
`det A · ∏ᵢ Bᵢᵢ ≤ det (A ⊙ B)`.

With `A = 1` this is Hadamard's inequality for `B`; with `B` the all-ones matrix it is an
equality.

**Proof** (Horn–Johnson). If `A` is singular the left side is `0` and `A ⊙ B ⪰ 0` (Schur product
theorem). Otherwise `A` is positive definite. Let `A'` be its leading `n × n` block and
`s = det A / det A'`, the Schur complement of `A'`. Then `A₀ = A - s Eₙₙ` is positive
semidefinite (its Schur complement is `0`), so `A ⊙ B = A₀ ⊙ B + s bₙₙ Eₙₙ` and, expanding along
the last row,
`det (A ⊙ B) = det (A₀ ⊙ B) + s bₙₙ det (A' ⊙ B') ≥ s bₙₙ det A' ∏_{i<n} bᵢᵢ = det A ∏ bᵢᵢ`.

## References

* A. Oppenheim, *Inequalities connected with definite Hermitian forms*, J. London Math. Soc.
  5 (1930), 114–119.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.8.16.
-/

open Matrix Finset

namespace Oppenheim

/-- Adding `t` to the bottom-right entry changes the determinant by `t` times the leading
principal minor. -/
theorem det_add_single {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : R) :
    (M + single (Fin.last n) (Fin.last n) t).det =
      M.det + t * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row _ (Fin.last n), det_succ_row M (Fin.last n)]
  have hsub : ∀ j : Fin (n + 1),
      (M + single (Fin.last n) (Fin.last n) t).submatrix (Fin.last n).succAbove j.succAbove =
        M.submatrix (Fin.last n).succAbove j.succAbove := by
    intro j
    ext a b
    simp only [submatrix_apply, Matrix.add_apply]
    rw [single_apply_of_row_ne (Fin.succAbove_ne _ a).symm, add_zero]
  simp_rw [hsub, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single (Fin.last n)]
  · rw [single_apply_same, Fin.succAbove_last, Fin.val_last, ← two_mul, pow_mul]
    simp
  · intro j hj
    rw [single_apply_of_col_ne _ _ (Ne.symm hj), mul_zero, zero_mul]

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
    refine (PosDef.fromBlocks₁₁ C D hBpd).2 ?_
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    · simp only [dotProduct, mulVec, Fin.sum_univ_one, star_trivial]
      rw [Subsingleton.elim (0 : Fin 1) 0]
      nlinarith [mul_self_nonneg (x 0)]
  have := hpsd.submatrix e.symm
  simpa [M] using this

/-- Oppenheim's inequality for positive definite `A`. -/
theorem det_mul_prod_le_of_posDef : ∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}, A.PosDef →
    B.PosSemidef → A.det * ∏ i, B i i ≤ (A ⊙ B).det
  | 0, A, B, _, _ => by simp
  | n + 1, A, B, hA, hB => by
    set A' := A.submatrix Fin.castSucc Fin.castSucc
    have hA' : A'.PosDef := hA.submatrix (Fin.castSucc_injective n)
    have hA'pos := hA'.det_pos
    set s := A.det / A'.det
    have hs : A.det = s * A'.det := by rw [div_mul_cancel₀ _ hA'pos.ne']
    have hs0 : 0 ≤ s := div_nonneg hA.det_pos.le hA'pos.le
    set A₀ := A + single (Fin.last n) (Fin.last n) (-s)
    have hlead : A₀.submatrix Fin.castSucc Fin.castSucc = A' := by
      ext i j
      simp only [A₀, submatrix_apply, Matrix.add_apply, A']
      rw [single_apply_of_row_ne (Fin.castSucc_lt_last i).ne', add_zero]
    have hdet0 : A₀.det = 0 := by
      rw [det_add_single, hs]
      ring
    have hherm : A₀.IsHermitian := by
      refine hA.isHermitian.add ?_
      change (single (Fin.last n) (Fin.last n) (-s))ᴴ = _
      rw [conjTranspose_single, star_trivial]
    have hA₀ : A₀.PosSemidef :=
      posSemidef_of_det_nonneg hherm (by rw [hlead]; exact hA') hdet0.ge
    have hsplit : A ⊙ B =
        A₀ ⊙ B + single (Fin.last n) (Fin.last n) (s * B (Fin.last n) (Fin.last n)) := by
      ext i j
      simp only [hadamard_apply, Matrix.add_apply, A₀, single_apply]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        subst h1 h2
        ring
      · ring
    have hsub : (A₀ ⊙ B).submatrix Fin.castSucc Fin.castSucc =
        A' ⊙ B.submatrix Fin.castSucc Fin.castSucc := by
      rw [submatrix_hadamard, hlead]
    have ih := det_mul_prod_le_of_posDef hA' (hB.submatrix Fin.castSucc)
    have h0 := (hA₀.hadamard hB).det_nonneg
    have hb := hB.diag_nonneg (i := Fin.last n)
    rw [hsplit, det_add_single, hsub, Fin.prod_univ_castSucc, hs]
    have : 0 ≤ s * B (Fin.last n) (Fin.last n) := mul_nonneg hs0 hb
    calc s * A'.det * ((∏ i : Fin n, B i.castSucc i.castSucc) * B (Fin.last n) (Fin.last n))
        = s * B (Fin.last n) (Fin.last n) * (A'.det * ∏ i : Fin n, B i.castSucc i.castSucc) := by
          ring
      _ ≤ s * B (Fin.last n) (Fin.last n) * (A' ⊙ B.submatrix Fin.castSucc Fin.castSucc).det :=
          mul_le_mul_of_nonneg_left ih this
      _ ≤ _ := by linarith

/-- **Oppenheim's inequality**: `det A · ∏ᵢ Bᵢᵢ ≤ det (A ⊙ B)` for positive semidefinite
`A, B`. -/
theorem det_mul_prod_le_det_hadamard {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  by_cases h : A.det = 0
  · rw [h, zero_mul]
    exact (hA.hadamard hB).det_nonneg
  · exact det_mul_prod_le_of_posDef (hA.posDef_iff_det_ne_zero.2 h) hB

end Oppenheim
