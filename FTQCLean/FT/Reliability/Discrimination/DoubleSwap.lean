/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Channel.KrausMap.KrausFamilyProd
import QICLean.Analysis.TraceInequality.TracePurity
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Overlaps of the two margins of orthogonal pure states

For two orthogonal unit vectors, the sum of the Hilbert–Schmidt overlaps
of their two margins is at most one.
We reshape the vectors as rectangular matrices. The right margins in
these coordinates are transposed, which leaves their overlap unchanged.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace Reliability.Bath

noncomputable section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

private def flipMat (B : Type) [DecidableEq B] : Matrix (B × B) (B × B) ℂ :=
  Matrix.of fun x y ↦ if x.swap = y then 1 else 0

omit [DecidableEq E] [Fintype E] in
private theorem flip_left {E : Type} (A : Matrix (B × B) E ℂ) (i j) :
    (flipMat B * A) i j = A i.swap j := by
  simp [Matrix.mul_apply, flipMat]

omit [DecidableEq B] [Fintype B] in
private theorem flip_right {B : Type} (A : Matrix B (E × E) ℂ) (i j) :
    (A * flipMat E) i j = A i j.swap := by
  simp [Matrix.mul_apply, flipMat, Prod.swap_eq_iff_eq_swap]

private theorem flip_sub_pos (B : Type) [Finite B] [DecidableEq B] :
    (1 - flipMat B).PosSemidef := by
  let : Fintype B := Fintype.ofFinite B
  have ha : (flipMat B)ᴴ = flipMat B := by
    ext i j
    simp only [conjTranspose_apply, flipMat, of_apply, apply_ite star, star_one, star_zero]
    have he : j.swap = i ↔ i.swap = j := Prod.swap_eq_iff_eq_swap.trans eq_comm
    simp only [he]
  have hb : flipMat B * flipMat B = 1 := by
    ext i j
    rw [flip_left]
    simp [flipMat, Matrix.one_apply]
  have hc : (1 - flipMat B) * (1 - flipMat B)ᴴ = (2 : ℂ) • (1 - flipMat B) := by
    rw [conjTranspose_sub, conjTranspose_one, ha, sub_mul, mul_sub, mul_sub, hb,
      one_mul, one_mul, mul_one, two_smul]
    abel
  have h := (posSemidef_self_mul_conjTranspose (1 - flipMat B)).smul
    (show (0 : ℂ) ≤ (2 : ℂ)⁻¹ by positivity)
  rwa [hc, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h

private theorem flip_trace (A C : Matrix B B ℂ) :
    (flipMat B * (A ⊗ₖ C)).trace = (A * C).trace := by
  simp only [Matrix.trace, diag_apply, flip_left, Fintype.sum_prod_type, kroneckerMap_apply,
    Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply]

private theorem flip_both (A C : Matrix B E ℂ) :
    flipMat B * ((A ⊗ₖ C) * flipMat E) = C ⊗ₖ A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [flip_left, flip_right]
  exact mul_comm _ _

omit [DecidableEq B] [DecidableEq E] in
/-- Two marginal overlaps from the probability of an antisymmetric
outcome on each of the two local swap tests. -/
theorem double_swap {A C : Matrix B E ℂ}
    (ha : (A * Aᴴ).trace = 1) (hc : (C * Cᴴ).trace = 1)
    (ho : (Aᴴ * C).trace = 0) :
    (A * Aᴴ * (C * Cᴴ)).trace.re + (Aᴴ * A * (Cᴴ * C)).trace.re ≤ 1 := by
  classical
  let D := A ⊗ₖ C
  have h := (flip_sub_pos B).trace_mul_nonneg
    ((flip_sub_pos E).mul_mul_conjTranspose_same D)
  have t₀ : (D * Dᴴ).trace = 1 := by
    rw [show D = A ⊗ₖ C from rfl, conjTranspose_kronecker, ← mul_kronecker_mul,
      trace_kronecker, ha, hc, one_mul]
  have t₁ : (flipMat B * (D * Dᴴ)).trace = (A * Aᴴ * (C * Cᴴ)).trace := by
    rw [show D = A ⊗ₖ C from rfl, conjTranspose_kronecker, ← mul_kronecker_mul,
      flip_trace]
  have t₂ : (D * flipMat E * Dᴴ).trace = (Aᴴ * A * (Cᴴ * C)).trace := by
    rw [trace_mul_cycle, trace_mul_comm, show D = A ⊗ₖ C from rfl,
      conjTranspose_kronecker, ← mul_kronecker_mul, flip_trace]
  have t₃ : (flipMat B * (D * flipMat E * Dᴴ)).trace = 0 := by
    rw [← Matrix.mul_assoc, show D = A ⊗ₖ C from rfl, flip_both,
      trace_mul_comm, conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker, ho, zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, t₀, t₁, t₂, t₃] at h
  have hs := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hs
  linarith

end

end Reliability.Bath
