/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetSuperadditive
import Mathlib.Analysis.MeanInequalities

/-!
# Determinant versus trace: the matrix AM–GM inequality

For a positive semidefinite real `n × n` matrix `A` (`n ≥ 1`):

* `det_rpow_le_trace_div` : `det A ^ (1/n) ≤ tr A / n`;
* `det_le_trace_div_pow` : `det A ≤ (tr A / n) ^ n`;
* `card_mul_det_rpow_le_trace_mul` : for `B` positive definite,
  `n · (det A · det B) ^ (1/n) ≤ tr (A B)`;
* `trace_mul_inv_smul` : the bound is attained at `B = det A ^ (1/n) • A⁻¹` when `A ≻ 0`, so
  `det A ^ (1/n) = min { tr (A B) / n : B ≻ 0, det B = 1 }` (Minkowski's variational formula).
-/

open Matrix Finset Real

namespace DetTrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix AM–GM**: `det A ^ (1/n) ≤ tr A / n` for positive semidefinite `A`. -/
theorem det_rpow_le_trace_div [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.det ^ (1 / Fintype.card n : ℝ) ≤ A.trace / Fintype.card n := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← finsetProd_rpow _ _ (fun i _ => hA.eigenvalues_nonneg i)]
  have h := geom_mean_le_arith_mean_weighted univ (fun _ => (1 / Fintype.card n : ℝ))
    hA.isHermitian.eigenvalues (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => hA.eigenvalues_nonneg i)
  refine h.trans (le_of_eq ?_)
  rw [← mul_sum]; ring

/-- `det A ≤ (tr A / n) ^ n` for positive semidefinite `A`. -/
theorem det_le_trace_div_pow [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.det ≤ (A.trace / Fintype.card n) ^ Fintype.card n := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := pow_le_pow_left₀ (rpow_nonneg hA.det_nonneg _) (det_rpow_le_trace_div hA)
    (Fintype.card n)
  rwa [← rpow_natCast, ← rpow_mul hA.det_nonneg, one_div_mul_cancel hn.ne', rpow_one] at h

/-- The trace–determinant inequality on `Fin k`, with `B` positive definite. -/
theorem card_mul_det_rpow_le_trace_mul_fin {k : ℕ} [NeZero k] {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    k * (A.det * B.det) ^ (1 / k : ℝ) ≤ (A * B).trace := by
  obtain ⟨C, -, -, hC⟩ := Cholesky.exists_cholesky hB
  have hM : (Cᵀ * A * C).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same C
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have htr : (Cᵀ * A * C).trace = (A * B).trace := by
    rw [← hC, trace_mul_comm (Cᵀ * A) C, ← mul_assoc, trace_mul_comm (C * Cᵀ) A]
  have hdet : (Cᵀ * A * C).det = A.det * B.det := by
    rw [← hC, det_mul, det_mul, det_mul, det_transpose]; ring
  have h := det_rpow_le_trace_div hM
  rw [Fintype.card_fin, htr, hdet] at h
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  rw [le_div_iff₀ hk] at h
  linarith

/-- **Trace–determinant inequality**: for `A ⪰ 0` and `B ≻ 0`,
`n · (det A · det B) ^ (1/n) ≤ tr (A B)`. -/
theorem card_mul_det_rpow_le_trace_mul [Nonempty n] {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosDef) :
    Fintype.card n * (A.det * B.det) ^ (1 / Fintype.card n : ℝ) ≤ (A * B).trace := by
  let e := (Fintype.equivFin n).symm
  have : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  have h := card_mul_det_rpow_le_trace_mul_fin (hA.submatrix e) (hB.submatrix e.injective)
  rw [det_submatrix_equiv_self, det_submatrix_equiv_self, submatrix_mul_equiv] at h
  have ht : ((A * B).submatrix e e).trace = (A * B).trace := by
    simp only [trace, Matrix.diag, submatrix_apply]
    exact e.sum_comp fun j => (A * B) j j
  rwa [ht] at h

/-- Equality case: `tr (A · (det A ^ (1/n) • A⁻¹)) = n · det A ^ (1/n)` for invertible `A`. -/
theorem trace_mul_inv_smul {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A * (A.det ^ (1 / Fintype.card n : ℝ) • A⁻¹)).trace =
      Fintype.card n * A.det ^ (1 / Fintype.card n : ℝ) := by
  rw [mul_smul_comm, mul_nonsing_inv A hA, trace_smul, trace_one, smul_eq_mul, mul_comm]

/-- The optimal `B = det A ^ (1/n) • A⁻¹` has determinant one. -/
theorem det_inv_smul [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    (A.det ^ (1 / Fintype.card n : ℝ) • A⁻¹).det = 1 := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [det_smul, det_nonsing_inv, ← rpow_natCast, ← rpow_mul hA.det_pos.le,
    one_div_mul_cancel hn.ne', rpow_one, Ring.inverse_eq_inv', mul_inv_cancel₀ hA.det_pos.ne']

end DetTrace
