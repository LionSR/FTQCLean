/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AuthenticationKeyLength
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convexity of the trace distance for a mixture over a probability measure

`QAuth.traceDistance_sum_smul_le` is the convexity of the trace distance for finite mixtures. Here
the mixture is the mean of a random matrix `σ x` over a probability measure; it is taken entry by
entry, `σ̄ i j = ∫ σ x i j`, so that no norm on matrices is needed.

* `Matrix.traceDistance_integral_le`: **`δ(ρ, σ̄) ≤ ∫ g`** for every integrable `g` with
  `δ(ρ, σ x) ≤ g x`, if the matrices are Hermitian with the trace of `ρ` and their entries are
  integrable.
-/

open Finset MeasureTheory ComplexConjugate
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- The mean of a random matrix, entry by entry. -/
noncomputable def meanMatrix (μ : Measure X) (σ : X → Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∫ x, σ x i j ∂μ

/-- **Convexity of the trace distance for a mean over a probability measure.** -/
theorem traceDistance_integral_le {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    {σ : X → Matrix n n ℂ} (hσ : ∀ x, (σ x).IsHermitian) (ht : ∀ x, (σ x).trace = ρ.trace)
    (hi : ∀ i j, Integrable (fun x => σ x i j) μ) {g : X → ℝ} (hg : Integrable g μ)
    (hle : ∀ x, traceDistance ρ (σ x) ≤ g x) :
    traceDistance ρ (meanMatrix μ σ) ≤ ∫ x, g x ∂μ := by
  set S := meanMatrix μ σ with hSdef
  have hS : S.IsHermitian := by
    ext i j
    simp only [hSdef, meanMatrix, conjTranspose_apply, of_apply, RCLike.star_def]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h := congrFun (congrFun (hσ x) i) j
    rw [conjTranspose_apply] at h
    exact h
  have htr : ∀ x, (σ x).trace = ∑ i, σ x i i := fun x => rfl
  have hSt : ρ.trace = S.trace := by
    change ρ.trace = ∑ i, ∫ x, σ x i i ∂μ
    rw [← integral_finsetSum _ fun i _ => hi i i]
    simp only [← htr, ht, integral_const, probReal_univ, one_smul]
  set P := (hρ.sub hS).posPartSupportProj
  have hP0 : 0 ≤ P := nonneg_iff_posSemidef.2 (hρ.sub hS).posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := (hρ.sub hS).posPartSupportProj_le_one
  -- the trace of `P σ x`, a linear function of the entries
  have htrP : ∀ x, (P * σ x).trace = ∑ i, ∑ j, P i j * σ x j i := fun x => rfl
  have hint : Integrable (fun x => (P * σ x).trace) μ := by
    simp only [htrP]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hi j i).const_mul _
  have hPS : (P * S).trace = ∫ x, (P * σ x).trace ∂μ := by
    simp only [htrP]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · refine sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        rfl
      · exact fun j _ => (hi j i).const_mul _
    · exact fun i _ => integrable_finsetSum _ fun j _ => (hi j i).const_mul _
  have hre : Integrable (fun x => (P * σ x).trace.re) μ := hint.re
  have h3 : ∫ x, ((P * ρ).trace.re - (P * σ x).trace.re) ∂μ =
      (P * ρ).trace.re - ∫ x, (P * σ x).trace.re ∂μ := by
    rw [integral_sub (integrable_const _) hre, integral_const, probReal_univ, one_smul]
  have h4 : ∫ x, (P * σ x).trace.re ∂μ = (∫ x, (P * σ x).trace ∂μ).re := integral_re hint
  have hval : traceDistance ρ S =
      ∫ x, ((P * ρ).trace.re - (P * σ x).trace.re) ∂μ := by
    rw [← (re_trace_posPart_eq_traceDistance hρ hS hSt).1,
      ← (hρ.sub hS).posPartSupportProj_mul_self, Matrix.mul_sub, trace_sub, Complex.sub_re, hPS,
      h3, h4]
  rw [hval]
  refine integral_mono ((integrable_const _).sub hre) hg fun x => ?_
  exact (re_trace_mul_sub_le_traceDistance hρ (hσ x) (ht x).symm hP0 hP1).trans (hle x)

end Matrix
