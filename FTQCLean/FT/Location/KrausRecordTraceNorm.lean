/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Analysis.TraceNorm.TraceNormContractivity
import QICLean.Analysis.TraceNorm.Variational

/-!
# Trace norms of whole Kraus outcome columns

All outcomes of one complete physical family are kept. The bound is
on arbitrary Hermitian inputs, not merely density states, and survives
the addition of an untouched reference register. It does not assert a norm
estimate for a nonpositive deviation between two different families.
-/

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace FTQCLean.KrausRecordTraceNorm

variable {O : Type} [Fintype O] {m n : ℕ}

/-- The trace norm of a positive semidefinite matrix is its trace. -/
theorem traceNorm_eq_re_trace_of_posSemidef {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.PosSemidef) : traceNorm X = X.trace.re := by
  rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg _ (nonneg_iff_posSemidef.mpr hX)]

/-- Completeness pays for all recorded outcomes at once. The trace
identity is valid without a positivity or normalization hypothesis. -/
theorem sum_outcome_trace (K : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ o, (K o * X * (K o)ᴴ).trace = X.trace := by
  calc
    _ = ∑ o, (((K o)ᴴ * K o) * X).trace := by
      exact sum_congr rfl fun o _ => (Matrix.trace_mul_comm _ _).trans
        (congrArg Matrix.trace (Matrix.mul_assoc _ _ _).symm)
    _ = X.trace := by
      rw [← trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]

/-- On a positive input the full sum of trace norms is its trace, with
no outcome selected, dropped, or renormalized. -/
theorem sum_outcome_traceNorm_of_psd (K : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ) = X.trace.re := by
  have he (o : O) : traceNorm (K o * X * (K o)ᴴ) = (K o * X * (K o)ᴴ).trace.re :=
    traceNorm_eq_re_trace_of_posSemidef _ (hX.mul_mul_conjTranspose_same _)
  simp_rw [he]
  rw [← Complex.re_sum, sum_outcome_trace K hK]

/-- Whole-record contraction of a complete physical family on the
signed Hermitian input space. No single-outcome estimate is substituted
for the outcome sum. -/
theorem sum_outcome_traceNorm_le (K : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ) ≤ traceNorm X := by
  have hp := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hn := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have h (o : O) : traceNorm (K o * X * (K o)ᴴ) ≤
      traceNorm (K o * X⁺ * (K o)ᴴ) + traceNorm (K o * X⁻ * (K o)ᴴ) := by
    conv_lhs => rw [← CFC.posPart_sub_negPart X (isSelfAdjoint_iff.mpr hX),
      Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_eq_add_neg]
    have he (A : Matrix (Fin m) (Fin m) ℂ) : traceNorm (-A) = traceNorm A := by
      rw [← neg_one_smul ℂ A, traceNorm_smul]
      simp
    simpa only [he] using traceNorm_add_le (K o * X⁺ * (K o)ᴴ) (-(K o * X⁻ * (K o)ᴴ))
  calc
    _ ≤ ∑ o, _ := sum_le_sum fun o _ => h o
    _ = traceNorm X := by
      rw [sum_add_distrib, sum_outcome_traceNorm_of_psd K hK _ hp,
        sum_outcome_traceNorm_of_psd K hK _ hn,
        hX.traceNorm_eq_re_trace_posPart_add_negPart]

omit [Fintype O] in
/-- The Hermitian input domain is preserved separately in each
outcome block, so another recorded instrument can use the same bound. -/
theorem outcome_isHermitian (K : O → Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (o : O) :
    (K o * X * (K o)ᴴ).IsHermitian := by
  change (K o * X * (K o)ᴴ)ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]


variable {R A B : Type} [Finite R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] {u v : ℕ}

/-- The actual matrix on reference and system, with external
equivalences only choosing contiguous finite matrix coordinates. -/
def referenced (i : Fin u ≃ R × A) (j : Fin v ≃ R × B) (K : Matrix B A ℂ) :
    Matrix (Fin v) (Fin u) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ K).submatrix j i

omit [Finite R] [Fintype A] [Fintype B] [DecidableEq A] in
theorem referenced_apply (i : Fin u ≃ R × A) (j : Fin v ≃ R × B)
    (K : Matrix B A ℂ) (b : Fin v) (a : Fin u) :
    referenced i j K b a = if (j b).1 = (i a).1 then K (j b).2 (i a).2 else 0 := by
  simp [referenced, Matrix.one_apply]

omit [Finite R] [Fintype A] [Fintype B] in
/-- An actually ideal idle slot is unchanged after adjoining a reference.
A noisy wait is not represented by this identity. -/
theorem referenced_one (i : Fin u ≃ R × A) :
    referenced i i (1 : Matrix A A ℂ) = 1 := by
  rw [referenced, one_kronecker_one, submatrix_one_equiv]

omit [Fintype A] in
/-- Tensoring with identity on the reference preserves completeness.
Different input and output physical dimensions are allowed. -/
theorem referenced_complete (K : O → Matrix B A ℂ) (hK : ∑ o, (K o)ᴴ * K o = 1)
    (i : Fin u ≃ R × A) (j : Fin v ≃ R × B) :
    ∑ o, (referenced i j (K o))ᴴ * referenced i j (K o) = 1 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have he (o : O) : (referenced i j (K o))ᴴ * referenced i j (K o) =
      ((1 : Matrix R R ℂ) ⊗ₖ ((K o)ᴴ * K o)).submatrix i i := by
    simp only [referenced, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
    rw [submatrix_mul_equiv _ _ _ j _, ← mul_kronecker_mul, Matrix.mul_one]
  simp_rw [he]
  apply Matrix.ext
  intro a b
  rw [Matrix.sum_apply]
  change (∑ o, (1 : Matrix R R ℂ) (i a).1 (i b).1 *
    ((K o)ᴴ * K o) (i a).2 (i b).2) = _
  rw [← mul_sum, ← Matrix.sum_apply, hK]
  change ((1 : Matrix R R ℂ) ⊗ₖ (1 : Matrix A A ℂ)).submatrix i i a b = _
  rw [one_kronecker_one, submatrix_one_equiv]

omit [Fintype A] in
/-- In particular, classical histories may change the next physical
family without touching the supplied reference. -/
theorem referenced_sum_outcome_traceNorm_le (K : O → Matrix B A ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (i : Fin u ≃ R × A) (j : Fin v ≃ R × B)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    ∑ o, traceNorm (referenced i j (K o) * X * (referenced i j (K o))ᴴ) ≤ traceNorm X :=
  sum_outcome_traceNorm_le _ (referenced_complete K hK i j) X hX

end FTQCLean.KrausRecordTraceNorm
