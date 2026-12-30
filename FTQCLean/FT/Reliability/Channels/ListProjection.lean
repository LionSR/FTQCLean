/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Analysis.TraceNorm.TraceNormContractivity

/-!
# One projection for all the errors in a list

Use a single spectral projection for the union of several Pauli bases.
Commutation up to
sign allows the upper bound on the frame operator for an approximate input
to control the part removed from every single column of that input.
-/

open Matrix
open scoped ComplexOrder

namespace Reliability.ListProjection

noncomputable section

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Sum over the allowed error labels without averaging. -/
def frame (T : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j, T j * X * (T j)ᴴ

/-- The sum of conjugations by Hermitian operators is self-adjoint
for the trace pairing. -/
theorem dual {T : J → Matrix ι ι ℂ} (ht : ∀ j, (T j).IsHermitian)
    (X Y : Matrix ι ι ℂ) :
    trace (frame T X * Y) = trace (frame T Y * X) := by
  simp only [frame, Finset.sum_mul, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(ht j).eq, Matrix.mul_assoc (T j * X), trace_mul_comm (T j * X),
    Matrix.mul_assoc (T j * Y)]

private theorem commute {T P : Matrix ι ι ℂ} (h : T * P = P * T ∨ T * P = -(P * T))
    (X : Matrix ι ι ℂ) :
    T * (P * X * Pᴴ) * Tᴴ = P * (T * X * Tᴴ) * Pᴴ := by
  calc
    _ = (T * P) * X * (T * P)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (P * T) * X * (P * T)ᴴ := by
      rcases h with h | h
      · rw [h]
      rw [h, neg_mul, conjTranspose_neg, neg_mul_neg]
    _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The frame commutes with conjugation by any operator commuting or
anticommuting with each error label. -/
theorem covariance {T : J → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}
    (h : ∀ j, T j * P = P * T j ∨ T j * P = -(P * T j)) (X : Matrix ι ι ℂ) :
    frame T (P * X * Pᴴ) = P * frame T X * Pᴴ := by
  simp only [frame, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ commute (h j) X

variable {K : Type*} [Fintype K]

/-- If the high part R is bounded after scaling by the frame of X,
its weight on a rotated input is bounded by the maximum eigenvalue
of the frame of that input times the trace of X. -/
theorem projected [DecidableEq ι] {T : J → Matrix ι ι ℂ} {P X R : Matrix ι ι ℂ}
    {B : Matrix ι K ℂ} {a b : ℝ} (ht : ∀ j, (T j).IsHermitian)
    (h : ∀ j, T j * P = P * T j ∨ T j * P = -(P * T j))
    (hp : P * Pᴴ = 1) (hx : X.PosSemidef)
    (hr : (frame T X - (a : ℂ) • R).PosSemidef)
    (hb : ((b : ℂ) • (1 : Matrix ι ι ℂ) - frame T (B * Bᴴ)).PosSemidef) :
    a * (trace (R * (P * B * (P * B)ᴴ))).re ≤ b * X.trace.re := by
  have hh := hr.re_trace_mul_nonneg (posSemidef_self_mul_conjTranspose (P * B))
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg, Matrix.smul_mul,
    trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hh
  refine hh.trans ?_
  have he : P * B * (P * B)ᴴ = P * (B * Bᴴ) * Pᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [he, dual ht, covariance h]
  have hw := (hb.mul_mul_conjTranspose_same P).re_trace_mul_nonneg hx
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hp, Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hw
  exact hw

end

end Reliability.ListProjection
