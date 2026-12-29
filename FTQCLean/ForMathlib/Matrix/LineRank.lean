/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.Reflections
import FTQCLean.ForMathlib.Matrix.EuclideanBridge

/-!
# Rank and overlap with a partial isometry

A rank-`b` operator has squared overlap at most `b/d` with the Choi
line of a partial isometry of rank `d`. This is the matrix version of
the Schmidt-rank test for a maximally entangled vector on a subspace.
-/

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

theorem frobenius_sq_projMatrix (Q : Submodule ℂ (ι → ℂ)) :
    ‖Q.projMatrix‖ ^ 2 = (Module.finrank ℂ Q : ℝ) := by
  apply Complex.ofReal_injective
  rw [← hsPair_self, hsPair, Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self,
    Complex.ofReal_natCast, Submodule.trace_projMatrix]

theorem norm_trace_sq_le_rank_mul (X : M) : ‖X.trace‖ ^ 2 ≤ X.rank * ‖X‖ ^ 2 := by
  let Q := LinearMap.range X.mulVecLin
  have hq : Q.projMatrix * X = X := by
    apply mulVecLin_injective
    refine LinearMap.ext fun x => ?_
    rw [mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, Submodule.projMatrix_mulVec_of_mem]
    exact ⟨x, rfl⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_hsPair_le Q.projMatrix X) 2
  rw [hsPair, Submodule.conjTranspose_projMatrix, hq, mul_pow, frobenius_sq_projMatrix,
    show Module.finrank ℂ Q = X.rank from finrank_range_mulVecLin _] at hh
  exact hh

theorem frobenius_projMatrix_mul_le (Q : Submodule ℂ (ι → ℂ)) (Y : M) :
    ‖Q.projMatrix * Y‖ ≤ ‖Y‖ := by
  by_cases hz : Q.projMatrix * Y = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  have h : hsPair (Q.projMatrix * Y) Y = hsPair (Q.projMatrix * Y) (Q.projMatrix * Y) := by
    rw [hsPair, hsPair, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
      Matrix.mul_assoc, Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc Q.projMatrix,
      Submodule.projMatrix_mul_self]
  have hc := norm_hsPair_le (Q.projMatrix * Y) Y
  rw [h, hsPair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq] at hc
  exact le_of_mul_le_mul_left hc (norm_pos_iff.mpr hz)

/-- A line formed by correcting the output of a rank-`d` projector by a
unitary has at most a `rank X / d` share of the squared mass of `X`. -/
theorem lineWeight_partial_isometry (Q : Submodule ℂ (ι → ℂ)) {U : M}
    (hu : U ∈ unitaryGroup ι ℂ) (X : M) :
    (Module.finrank ℂ Q : ℝ) * lineWeight (U * Q.projMatrix) X ≤ X.rank * ‖X‖ ^ 2 := by
  have hu₁ : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have hu₂ : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hq : ‖U * Q.projMatrix‖ ^ 2 = (Module.finrank ℂ Q : ℝ) := by
    apply Complex.ofReal_injective
    rw [← hsPair_self, hsPair, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
      hu₁, Matrix.one_mul, ← hsPair, hsPair_self, frobenius_sq_projMatrix]
  have hX : ‖Uᴴ * X‖ ^ 2 = ‖X‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hsPair_self, ← hsPair_self, hsPair, hsPair, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu₂, Matrix.one_mul]
  have hr := congrArg (· ^ 2) (norm_mul_sqrt_lineWeight (U * Q.projMatrix) X)
  rw [mul_pow, Real.sq_sqrt (lineWeight_nonneg _ _), hq] at hr
  rw [hr, hsPair, conjTranspose_mul, Submodule.conjTranspose_projMatrix, Matrix.mul_assoc]
  refine (norm_trace_sq_le_rank_mul _).trans (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
  · exact_mod_cast (rank_mul_le_right _ _).trans (rank_mul_le_right _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (frobenius_projMatrix_mul_le Q (Uᴴ * X)) 2).trans_eq hX

end Matrix
