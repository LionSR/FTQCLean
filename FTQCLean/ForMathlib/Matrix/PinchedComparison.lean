/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module

/-!
# Comparing a positive contraction with a check-preserving action

Let `G` be a projection and `X` a positive contraction. A positive
factor with block `G + a/(1+a) G X G` on the range of `G` admits two
completions. With value `1-a` on the other block it lies below `1+X`.
With the reciprocal value it dominates `1+(a/2)X`. Thus a product of
such comparisons pays only on the blocks where checks fail.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] {G X : Matrix n n ℂ} {a p q r : ℝ}

/-- The operator form of the weighted two-term square inequality. -/
theorem smul_add_mul_conjTranspose_le (hx : 0 ≤ X) (V W : Matrix n n ℂ)
    (hp : 0 < p + q) (hr : (p + q) * r = p * q) :
    r • ((V + W) * X * (V + W)ᴴ) ≤ p • (V * X * Vᴴ) + q • (W * X * Wᴴ) := by
  apply le_of_smul_le_smul_left _ hp
  rw [smul_smul, hr]
  apply sub_nonneg.1
  refine ((nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same
    (p • V - q • W)).nonneg.trans_eq ?_
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, conjTranspose_add,
    conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul]
  module

variable [DecidableEq n]

/-- A Hermitian operator dominated by itself upon squaring is a contraction. -/
theorem IsHermitian.le_one_of_mul_le (h : X.IsHermitian) (hle : X * X ≤ X) : X ≤ 1 := by
  have h₁ := (posSemidef_self_mul_conjTranspose (1 - X)).nonneg
  rw [(isHermitian_one.sub h).eq] at h₁
  apply sub_nonneg.mp
  calc
    _ ≤ (1 - X) * (1 - X) + (X - X * X) := add_nonneg h₁ (sub_nonneg.mpr hle)
    _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel

/-- A factor compressed on the successful block and constant on its complement. -/
noncomputable def pinchedFactor (G X : Matrix n n ℂ) (a c : ℝ) : Matrix n n ℂ :=
  G + (a / (1 + a)) • (G * X * G) + c • (1 - G)

theorem pinchedFactor_nonneg (hg : IsStarProjection G) (hx : 0 ≤ X)
    (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ pinchedFactor G X a c := by
  have h : 0 ≤ G * X * G := by
    simpa only [show Gᴴ = G from hg.isSelfAdjoint] using
      ((nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same G).nonneg
  exact add_nonneg (add_nonneg hg.nonneg (smul_nonneg (by positivity) h))
    (smul_nonneg hc hg.one_sub_nonneg)

private theorem compress_compl_le (hg : IsStarProjection G) (hx : X ≤ 1) :
    (1 - G) * X * (1 - G)ᴴ ≤ 1 - G := by
  have h := ((le_iff.mp hx).mul_mul_conjTranspose_same (1 - G)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    show (1 - G)ᴴ = 1 - G from hg.one_sub.isSelfAdjoint,
    show (1 - G) * (1 - G) = 1 - G from hg.one_sub.isIdempotentElem] at h
  rw [show (1 - G)ᴴ = 1 - G from hg.one_sub.isSelfAdjoint]
  exact sub_nonneg.1 h

/-- **Pinched comparison.** Both completions have the same successful
block. The ratio on the failure block is exactly `(1-a)⁻²`. -/
theorem pinchedFactor_bounds (hg : IsStarProjection G) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (ha : 0 < a) (ha' : a < 1) :
    pinchedFactor G X a (1 - a) ≤ 1 + X ∧
      1 + (a / 2) • X ≤ pinchedFactor G X a (1 - a)⁻¹ := by
  have hh : Gᴴ = G := hg.isSelfAdjoint
  have h₀ := compress_compl_le hg hx'
  have he : G + (1 - G) = 1 := add_sub_cancel _ _
  constructor
  · have hb := smul_add_mul_conjTranspose_le hx 1 (-(1 - G)) (p := 1) (q := a)
      (r := a / (1 + a)) (by positivity) (by field_simp)
    rw [show 1 + -(1 - G) = G by abel, hh, one_mul, conjTranspose_one, mul_one, one_smul,
      conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hb
    have h := hb.trans (add_le_add_right (smul_le_smul_of_nonneg_left h₀ ha.le) _)
    unfold pinchedFactor
    refine (add_le_add_left (add_le_add_right h G) _).trans_eq ?_
    rw [sub_smul, one_smul]
    abel
  · have h1 : 0 < 1 - a := by linarith
    have h2 : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp; ring
    have hp : 0 ≤ (1 - a)⁻¹ - 1 := h2.symm ▸ (by positivity : 0 ≤ a / (1 - a))
    have hb := smul_add_mul_conjTranspose_le hx G (1 - G) (p := a / (1 + a))
      (q := (1 - a)⁻¹ - 1) (r := a / 2) (by positivity) (by rw [h2]; field_simp; ring)
    rw [he, one_mul, conjTranspose_one, mul_one, hh] at hb
    have h := hb.trans (add_le_add_right (smul_le_smul_of_nonneg_left h₀ hp) _)
    unfold pinchedFactor
    refine (add_le_add_right h 1).trans_eq ?_
    rw [sub_smul, one_smul]
    abel

end Matrix
