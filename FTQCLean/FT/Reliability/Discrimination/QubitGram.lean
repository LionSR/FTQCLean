/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.DoubleSwap

/-!
# A quantitative Gram bound for complementary qubit outputs

We use the trace of the square to measure the displacement of the tracial
state. For a trace-two positive qubit matrix M this displacement squared is
tr(M²)/2 − 1. Subtracting the tracial part in Cauchy–Schwarz and using the
two swaps gives a determinant bound on the Gram matrix of the two environment
states.
-/

open Matrix
open scoped ComplexOrder

namespace Reliability.Bath

noncomputable section

abbrev Q := Fin 2

variable {B E : Type} [Fintype B] [Fintype E]

/-- The squared Hilbert–Schmidt norm. -/
def hs (X : Matrix B E ℂ) : ℝ := (Xᴴ * X).trace.re

/-- The squared displacement of the maximally mixed qubit.
The input M is the image of the identity. -/
def biasSq (M : Matrix Q Q ℂ) : ℝ := (M * M).trace.re / 2 - 1

/-- A lower bound on squared singular values of the complementary map. -/
def loss (M : Matrix Q Q ℂ) : ℝ := 1 - √(1 - biasSq M)

theorem hs_nonneg (X : Matrix B E ℂ) : 0 ≤ hs X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem hs_adjoint (X : Matrix B E ℂ) : hs Xᴴ = hs X := by
  rw [hs, hs, conjTranspose_conjTranspose, trace_mul_comm]

theorem hs_transpose (X : Matrix B E ℂ) : hs Xᵀ = hs X := by
  rw [hs, hs, ← trace_transpose (Xᵀᴴ * Xᵀ), transpose_mul,
    transpose_transpose, trace_mul_comm]
  rfl

theorem biasSq_nonneg {M : Matrix Q Q ℂ} (hm : M.IsHermitian) (ht : M.trace = 2) :
    0 ≤ biasSq M := by
  have h := hm.trace_re_sq_le_card_mul_trace_sq_re
  rw [ht, sq M] at h
  norm_num at h
  unfold biasSq
  linarith

theorem biasSq_pos {M : Matrix Q Q ℂ} (hm : M.IsHermitian) (ht : M.trace = 2)
    (hu : M ≠ 1) : 0 < biasSq M := by
  refine lt_of_le_of_ne (biasSq_nonneg hm ht) ?_
  intro h
  apply hu
  obtain ⟨r, hr⟩ := hm.trace_re_sq_eq_card_mul_trace_sq_re_iff.mp (by
    unfold biasSq at h
    rw [sq M, ht]
    norm_num
    linarith)
  rw [hr, trace_smul, trace_one] at ht
  norm_num [Q] at ht
  have : r = 1 := by linarith
  rw [hr, this, Complex.ofReal_one, one_smul]

theorem loss_nonneg {M : Matrix Q Q ℂ} (hm : M.IsHermitian) (ht : M.trace = 2) :
    0 ≤ loss M := by
  have h := biasSq_nonneg hm ht
  exact sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)

theorem loss_pos {M : Matrix Q Q ℂ} (hm : M.IsHermitian) (ht : M.trace = 2)
    (hu : M ≠ 1) : 0 < loss M := by
  have h := biasSq_pos hm ht hu
  exact sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))

theorem loss_le_one (M : Matrix Q Q ℂ) : loss M ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

private theorem gram_form (A B : Matrix E E ℂ) (x y : ℝ) :
    let D := (x : ℂ) • A + (y : ℂ) • B
    (D * D).trace.re = (A * A).trace.re * x ^ 2 +
      2 * (A * B).trace.re * x * y + (B * B).trace.re * y ^ 2 := by
  dsimp only
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
    trace_smul, smul_eq_mul, trace_mul_comm B A, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem centered {A B : Matrix Q Q ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h₁ : A.trace = 1) (h₂ : B.trace = 1) :
    ((A * B).trace.re - 1 / 2) ^ 2 ≤
      ((A * A).trace.re - 1 / 2) * ((B * B).trace.re - 1 / 2) := by
  have hp (x : ℝ) : 0 ≤ ((A * A).trace.re - 1 / 2) * (x * x) +
      (2 * (A * B).trace.re - 1) * x + ((B * B).trace.re - 1 / 2) := by
    have hh := (ha.smul (k := (x : ℂ)) (by simp [IsSelfAdjoint])).add hb
    have h := hh.trace_re_sq_le_card_mul_trace_sq_re
    have hw := gram_form A B x 1
    simp only [Complex.ofReal_one, one_smul] at hw
    rw [sq (_ + B), hw, trace_add, trace_smul, h₁, h₂] at h
    norm_num at h
    linarith
  have h := discrim_le_zero hp
  unfold discrim at h
  linarith

private theorem quadratic {a b d : ℝ} (hw : 0 ≤ a + b) (h : d ^ 2 ≤ a * b)
    (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * d * x * y + b * y ^ 2 := by
  by_cases ha : 0 < a
  · apply nonneg_of_mul_nonneg_right _ ha
    nlinarith only [sq_nonneg (a * x + d * y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  have he : a = 0 := by
    by_contra hn
    have hn' : a < 0 := lt_of_le_of_ne (le_of_not_gt ha) hn
    exact not_lt.mpr ((sq_nonneg d).trans h) (mul_neg_of_neg_of_pos hn' (by linarith))
  subst a
  have : d = 0 := by nlinarith
  rw [this]
  have hb : 0 ≤ b := by linarith
  linarith [mul_nonneg hb (sq_nonneg y)]

private theorem eigen_lower {p r q u : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hw : p + r ≤ 2) (hd : u ≤ p * r - q ^ 2) (hu : 0 ≤ u) (x y : ℝ) :
    (1 - √(1 - u)) * (x ^ 2 + y ^ 2) ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  let c := 1 - √(1 - u)
  have ht : 4 * u ≤ (p + r) ^ 2 := by nlinarith [sq_nonneg (p - r)]
  have h₁ : u ≤ 1 := by nlinarith
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
  have hcc : 2 * c - c ^ 2 = u := by
    unfold c
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr h₁)]
  have hcl : c ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hcs : c ^ 2 ≤ u := by nlinarith
  have hw' : 2 * c ≤ p + r :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith)
  have hd' : q ^ 2 ≤ (p - c) * (r - c) := by
    nlinarith [mul_le_mul_of_nonneg_right hw hc]
  have h := quadratic (by linarith : 0 ≤ (p - c) + (r - c)) hd' x y
  change c * _ ≤ _
  linarith

private theorem purity (A : Matrix Q E ℂ) (ha : (A * Aᴴ).trace = 1) :
    (A * Aᴴ * (A * Aᴴ)).trace.re ≤ 1 := by
  have h := posSemidef_self_mul_conjTranspose A
  have hh := h.trace_smul_one_sub_self_posSemidef
  rw [ha, one_smul] at hh
  have hg := h.trace_mul_nonneg hh
  rw [mul_sub, mul_one, trace_sub, ha] at hg
  simpa using (Complex.nonneg_iff.mp hg).1

private theorem cycle_purity (A : Matrix Q E ℂ) :
    (Aᴴ * A * (Aᴴ * A)).trace = (A * Aᴴ * (A * Aᴴ)).trace := by
  rw [← Matrix.mul_assoc, trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

/-- The Gram matrix of the two environment states dominates a multiple of
the identity determined solely by the output of the tracial qubit. -/
theorem gram_bound {A C : Matrix Q E ℂ}
    (ha : (A * Aᴴ).trace = 1) (hc : (C * Cᴴ).trace = 1)
    (ho : (Aᴴ * C).trace = 0) (x y : ℝ) :
    loss (A * Aᴴ + C * Cᴴ) * (x ^ 2 + y ^ 2) ≤
      hs ((x : ℂ) • (Aᴴ * A) + (y : ℂ) • (Cᴴ * C)) := by
  have hh := ((posSemidef_conjTranspose_mul_self A).isHermitian.smul
    (k := (x : ℂ)) (by simp [IsSelfAdjoint])).add
    ((posSemidef_conjTranspose_mul_self C).isHermitian.smul
      (k := (y : ℂ)) (by simp [IsSelfAdjoint]))
  have h₁ := posSemidef_self_mul_conjTranspose A
  have h₂ := posSemidef_self_mul_conjTranspose C
  have h₃ := h₁.isHermitian.add h₂.isHermitian
  have ht : (A * Aᴴ + C * Cᴴ).trace = 2 := by rw [trace_add, ha, hc, one_add_one_eq_two]
  rw [hs, hh.eq, gram_form, cycle_purity, cycle_purity, loss]
  refine eigen_lower (Complex.nonneg_iff.mp (h₁.trace_mul_nonneg h₁)).1
    (Complex.nonneg_iff.mp (h₂.trace_mul_nonneg h₂)).1
    (by linarith [purity A ha, purity C hc]) ?_ (biasSq_nonneg h₃ ht) _ _
  have h₄ := centered h₁.isHermitian h₂.isHermitian ha hc
  have hs₀ := (Complex.nonneg_iff.mp ((posSemidef_conjTranspose_mul_self A).trace_mul_nonneg
    (posSemidef_conjTranspose_mul_self C))).1
  have hd := double_swap ha hc ho
  have hd' := sq_le_sq₀ hs₀ (show 0 ≤ 1 - (A * Aᴴ * (C * Cᴴ)).trace.re by linarith)
  have h := hd'.mpr (by linarith)
  unfold biasSq
  rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm (C * Cᴴ) (A * Aᴴ)]
  simp only [Complex.add_re]
  linarith

end

end Reliability.Bath
