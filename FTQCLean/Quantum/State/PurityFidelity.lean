/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.State.PurificationOverlap
import FTQCLean.Quantum.Code.ApproximateQEC
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# From purity to fidelity with a uniform state

The elementary Rényi ordering `H₁/₂ ≥ H₂` gives a sharp conversion.
We use two applications of Hilbert–Schmidt Cauchy–Schwarz, with
no choice of eigenbasis. Equality holds on flat spectra, including
rank-deficient ones.
-/

open Capacity ApproxQEC Real
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {A : Type} [Fintype A] [DecidableEq A] {ρ σ ω : Matrix A A ℂ}

/-- Purity relative to the uniform value, minus one.
For states this is the chi-squared divergence from `I / D`. -/
noncomputable def purityGap (ρ : Matrix A A ℂ) : ℝ :=
  Fintype.card A * (ρ * ρ).trace.re - 1

omit [DecidableEq A] in
theorem purityGap_nonneg (hp : ρ.IsHermitian) (ht : ρ.trace = 1) : 0 ≤ purityGap ρ := by
  have h := normSq_trace_le ρ
  rw [hsNormSq_eq_re_trace, hp.eq, ht, map_one] at h
  exact sub_nonneg.mpr h

theorem purityGap_le_of_cap {c : ℝ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hc : ρ ≤ c • (1 : Matrix A A ℂ)) :
    purityGap ρ ≤ Fintype.card A * c - 1 := by
  have h := hp.re_trace_mul_le_re_trace_mul hc
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, ht, Complex.smul_re, Complex.one_re,
    smul_eq_mul, mul_one] at h
  exact sub_le_sub (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) le_rfl

open scoped Classical in
private theorem trace_sqrt_sq_mul_purity {B : Type} [Fintype B] {ρ : Matrix B B ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    1 ≤ (CFC.sqrt ρ).trace.re ^ 2 * (ρ * ρ).trace.re := by
  let X := CFC.sqrt ρ
  let Y := CFC.sqrt X
  have hx : X * X = ρ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have hy : Y * Y = X := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have hx' : Xᴴ = X := conjTranspose_cfc_sqrt _
  have hy' : Yᴴ = Y := conjTranspose_cfc_sqrt _
  have h₁ := normSq_trace_mul_le Y (Y * X)
  rw [← Matrix.mul_assoc, hy, hx, ht, map_one, hsNormSq_eq_re_trace, hy', hy,
    hsNormSq_eq_re_trace, conjTranspose_mul, hx', hy', ← Matrix.mul_assoc,
    Matrix.mul_assoc X Y Y, hy, hx] at h₁
  have h₂ := normSq_trace_mul_le ρ X
  rw [hsNormSq_eq_re_trace, hp.isHermitian.eq, hsNormSq_eq_re_trace, hx', hx, ht,
    Complex.one_re, mul_one, Complex.normSq_apply] at h₂
  have h₃ : (ρ * X).trace.re ^ 2 ≤ (ρ * ρ).trace.re :=
    by nlinarith only [h₂, sq_nonneg (ρ * X).trace.im]
  have h₄ := pow_le_pow_left₀ zero_le_one h₁ 2
  rw [one_pow, mul_pow] at h₄
  exact h₄.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))

/-- **Collision bound on fidelity.** The square of root fidelity
to the uniform state is at least the reciprocal of relative purity. -/
theorem inv_le_rootFidelity_uniform_sq [Nonempty A]
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (1 + purityGap ρ)⁻¹ ≤
      rootFidelity ρ ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) ^ 2 := by
  have hD : 0 < (Fintype.card A : ℝ) := by positivity
  have h₁ := (Complex.re_le_norm _).trans (norm_trace_sqrt_mul_sqrt_le_rootFidelity ρ
    ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)))
  rw [PosSemidef.one.sqrt_smul (by positivity), CFC.sqrt_one, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, Complex.smul_re, smul_eq_mul] at h₁
  have h₀ : 0 ≤ (CFC.sqrt ρ).trace.re :=
    (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).trace_nonneg).1
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2)
  have hχ := purityGap_nonneg hp.isHermitian ht
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_le_iff_one_le_mul₀ (by positivity),
    purityGap, add_sub_cancel, mul_assoc, mul_left_comm ((CFC.sqrt ρ).trace.re ^ 2),
    inv_mul_cancel_left₀ hD.ne']
  exact trace_sqrt_sq_mul_purity hp ht

end Matrix
