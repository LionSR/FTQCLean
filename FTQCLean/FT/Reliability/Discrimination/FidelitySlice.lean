/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityFactor

/-!
# Testing one of two environments

An effect on the first factor of an operator produces an operator on
the second factor. A Hermitian test and two positive diagonal weights
can be applied simultaneously to a Gram factorization.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Bath

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Partial trace after weighting the first factor. -/
def slice (B : Type) [Fintype B] [DecidableEq B] :
    Matrix A A ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun H :=
    { toFun := fun X ↦ ((H ⊗ₖ (1 : Matrix B B ℂ)) * X).partialTraceLeft
      map_add' := by
        intro X Y
        ext i j
        simp [Matrix.mul_add, partialTraceLeft_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        ext i j
        simp [Matrix.mul_smul, partialTraceLeft_apply, Finset.mul_sum] }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro P
    ext i j
    simp [add_kronecker, Matrix.add_mul, partialTraceLeft_apply, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro P
    ext i j
    simp [smul_kronecker, Matrix.smul_mul, partialTraceLeft_apply, Finset.mul_sum]

variable [DecidableEq B]

theorem slice_pure (H X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    slice B H (X ⊗ₖ Y) = (H * X).trace • Y := by
  change ((H ⊗ₖ (1 : Matrix B B ℂ)) * (X ⊗ₖ Y)).partialTraceLeft = _
  rw [← mul_kronecker_mul, one_mul, partialTraceLeft_kronecker]

theorem slice_one [DecidableEq A] (X : Matrix (A × B) (A × B) ℂ) :
    slice B (1 : Matrix A A ℂ) X = X.partialTraceLeft := by
  change (((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) * X).partialTraceLeft = _
  rw [one_kronecker_one, one_mul]

theorem trace_slice (H : Matrix A A ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (slice B H X).trace = ((H ⊗ₖ (1 : Matrix B B ℂ)) * X).trace := trace_partialTraceLeft _

private theorem factor_slice (U : Matrix A A ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    ((U ⊗ₖ (1 : Matrix B B ℂ)) * X * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ).partialTraceLeft =
      slice B (Uᴴ * U) X := by
  let L : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := fun P ↦ ((U ⊗ₖ (1 : Matrix B B ℂ)) * P * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ).partialTraceLeft
      map_add' := by
        intro P R
        ext i j
        simp [Matrix.mul_add, Matrix.add_mul, partialTraceLeft_apply,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c P
        ext i j
        simp [Matrix.mul_smul, Matrix.smul_mul, partialTraceLeft_apply,
          Finset.mul_sum] }
  change L X = _
  suffices L = slice B (Uᴴ * U) from DFunLike.congr_fun this X
  apply linearMap_ext_kronecker
  intro P R
  change ((U ⊗ₖ (1 : Matrix B B ℂ)) * (P ⊗ₖ R) * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ).partialTraceLeft = _
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, mul_one, partialTraceLeft_kronecker, slice_pure, trace_mul_cycle]

theorem Gram.slicePos {P X Y : Matrix (A × B) (A × B) ℂ} (h : Gram P X Y)
    {H : Matrix A A ℂ} (hh : H.PosSemidef) :
    Gram (slice B H P) (slice B H X) (slice B H Y) := by
  classical
  let U := CFC.sqrt H
  have he : Uᴴ * U = H := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hh.nonneg
  have ht := (h.transform (U ⊗ₖ (1 : Matrix B B ℂ)) (U ⊗ₖ (1 : Matrix B B ℂ))).traceLeft
  rwa [factor_slice, factor_slice, factor_slice, he] at ht

theorem Gram.slicePair {P X Y : Matrix (A × B) (A × B) ℂ} (h : Gram P X Y)
    {T U : Matrix A A ℂ} (ht : T.PosSemidef) (hu : U.PosSemidef) :
    Gram (slice B (T + U) P) (slice B (T - U) X) (slice B (T + U) Y) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [sub_eq_add_neg]
  exact (h.slicePos ht).add (h.slicePos hu).neg

end

end Reliability.Bath
