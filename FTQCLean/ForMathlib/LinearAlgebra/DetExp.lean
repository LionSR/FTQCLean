/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SimultaneousTriangularization
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# `det (exp A) = exp (tr A)`

This is the TODO in `Mathlib.Analysis.Normed.Algebra.MatrixExponential`. Triangularize
`A = P T P⁻¹`. Then `exp T` is upper triangular, and its diagonal is `exp (Tᵢᵢ)` because the
diagonal of `Tᵏ` is `Tᵢᵢᵏ`. Hence `det (exp A) = det (exp T) = ∏ exp Tᵢᵢ = exp (tr T) = exp (tr A)`.

* `DetExp.exp_diag` : `(exp T)ᵢᵢ = exp Tᵢᵢ` for upper triangular `T`.
* `DetExp.det_exp`, `DetExp.det_exp'` : **Liouville's formula** for `Fin n` and for arbitrary
  finite index types.
* `DetExp.det_exp_eq_one` : `tr A = 0 ⟹ det (exp A) = 1`, so the exponential maps `𝔰𝔩ₙ` into
  `SLₙ`.
* `DetExp.norm_det_exp` : `|det exp A| = exp (Re tr A)`.

## References

* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, CUP (1991), §6.2.
-/

open Matrix NormedSpace

namespace DetExp

variable {n : ℕ}

theorem pow_diag {K : Type*} [Field K] {T : Matrix (Fin n) (Fin n) K} (hT : T.IsUpperTriangular)
    (k : ℕ) (i : Fin n) : (T ^ k) i i = T i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, SimultaneousTriangularization.diag_mul_of_upperTriangular (hT.pow k) hT, ih,
      pow_succ]

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra in
/-- The diagonal of the exponential of an upper triangular matrix. -/
theorem exp_diag {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (i : Fin n) :
    exp T i i = Complex.exp (T i i) := by
  have h := exp_series_hasSum_exp' (𝕂 := ℂ) T
  have hi : HasSum (fun k : ℕ => ((k.factorial⁻¹ : ℂ) • T ^ k) i i) (exp T i i) :=
    Pi.hasSum.mp (Pi.hasSum.mp h i) i
  simp only [Matrix.smul_apply, pow_diag hT, smul_eq_mul] at hi
  have hz := exp_series_hasSum_exp' (𝕂 := ℂ) (T i i)
  simp only [smul_eq_mul] at hz
  rw [hi.unique hz, Complex.exp_eq_exp_ℂ]

/-- **Liouville's formula**: `det (exp A) = exp (tr A)` for complex square matrices. -/
theorem det_exp (A : Matrix (Fin n) (Fin n) ℂ) : (exp A).det = Complex.exp A.trace := by
  obtain ⟨P, hT⟩ := Triangularization.exists_conj_blockTriangular A
  set T := ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * A * P
  have h1 : (exp A).det = (exp T).det := by
    rw [Matrix.exp_units_conj', det_units_conj']
  have h2 : A.trace = T.trace := by rw [trace_units_conj']
  rw [h1, h2, det_of_isUpperTriangular hT.exp, trace, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_diag hT i

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra in
theorem exp_reindex {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : m ≃ p) (A : Matrix m m ℂ) : exp (reindex e e A) = reindex e e (exp A) := by
  have := map_exp (reindexAlgEquiv ℂ ℂ e) (continuous_id.matrix_reindex e e) A
  rw [coe_reindexAlgEquiv] at this
  exact this.symm

theorem trace_reindex {m p : Type*} [Fintype m] [Fintype p] (e : m ≃ p) (A : Matrix m m ℂ) :
    (reindex e e A).trace = A.trace := by
  simp only [trace, reindex_apply, submatrix_apply, diag]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- **Liouville's formula** `det (exp A) = exp (tr A)` for complex matrices over any finite index
type. -/
theorem det_exp' {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    (exp A).det = Complex.exp A.trace := by
  let e := Fintype.equivFin m
  rw [← det_reindex_self e, ← exp_reindex, det_exp, trace_reindex]

/-- The exponential of a traceless matrix has determinant one. -/
theorem det_exp_eq_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (h : A.trace = 0) : (exp A).det = 1 := by
  rw [det_exp', h, Complex.exp_zero]

/-- `|det (exp A)| = exp (Re tr A)`. -/
theorem norm_det_exp {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖(exp A).det‖ = Real.exp A.trace.re := by
  rw [det_exp', Complex.norm_exp]

end DetExp
