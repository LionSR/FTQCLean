/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTensor

/-!
# Three estimates for traces of inverses

The matrices need not commute. We obtain the upper estimate by expanding
the inverse at the upper scalar interpolation node. We will apply the
estimate to the outputs of a channel with one depolarizing qubit.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Inverse

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem left {A : Matrix ι ι ℂ} (ha : A.PosDef) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')

theorem right {A : Matrix ι ι ℂ} (ha : A.PosDef) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')

theorem left_mul {A : Matrix ι ι ℂ} (ha : A.PosDef) (X : Matrix ι ι ℂ) :
    A⁻¹ * (A * X) = X := by rw [← Matrix.mul_assoc, left ha, one_mul]

theorem right_mul {A : Matrix ι ι ℂ} (ha : A.PosDef) (X : Matrix ι ι ℂ) :
    A * (A⁻¹ * X) = X := by rw [← Matrix.mul_assoc, right ha, one_mul]

omit [DecidableEq ι] in
theorem trace_form {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (X : Matrix ι ι ℂ) :
    0 ≤ (Xᴴ * A * X).trace.re :=
  (Complex.le_def.mp (ha.conjTranspose_mul_mul_same X).trace_nonneg).1

omit [DecidableEq ι] in
private theorem form_mono {A B : Matrix ι ι ℂ} (h : (B - A).PosSemidef)
    (X : Matrix ι ι ℂ) : (Xᴴ * A * X).trace.re ≤ (Xᴴ * B * X).trace.re := by
  have hf := trace_form h X
  rw [mul_sub, sub_mul, trace_sub, Complex.sub_re] at hf
  exact sub_nonneg.mp hf

private theorem inv_form {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (c : ℝ) (hc : 0 ≤ c) (h : (B - c • A).PosSemidef) (X : Matrix ι ι ℂ) :
    c * (Xᴴ * B⁻¹ * X).trace.re ≤ (Xᴴ * A⁻¹ * X).trace.re := by
  have h₁ := form_mono h (B⁻¹ * X)
  have h₂ := trace_form ha.posSemidef (A⁻¹ * X - c • (B⁻¹ * X))
  simp only [conjTranspose_mul, hb.inv.isHermitian.eq, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_assoc, right_mul hb, trace_smul, Complex.smul_re, smul_eq_mul] at h₁
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul,
    ha.inv.isHermitian.eq, hb.inv.isHermitian.eq] at h₂
  simp only [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, Matrix.mul_assoc,
    right_mul ha, left_mul ha, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at h₂
  simp only [Matrix.mul_assoc]
  linarith [mul_le_mul_of_nonneg_left h₁ hc]

/-- The quadratic contribution of a perturbation X at A. -/
def energy (A X : Matrix ι ι ℂ) : ℝ :=
  (A⁻¹ * X * A⁻¹ * X * A⁻¹).trace.re

private theorem expansion {A B : Matrix ι ι ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (t : ℝ) :
    let V := (t • A - B) * A⁻¹
    (Vᴴ * B⁻¹ * V).trace.re =
      t ^ 2 * B⁻¹.trace.re - 2 * t * A⁻¹.trace.re + (A⁻¹ * B * A⁻¹).trace.re := by
  dsimp only
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, ha.inv.isHermitian.eq,
    ha.isHermitian.eq, hb.isHermitian.eq, star_trivial]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, left ha, right ha,
    left_mul hb, right hb, one_mul, mul_one, Matrix.mul_assoc, trace_smul, trace_sub,
    Complex.smul_re, Complex.sub_re, smul_eq_mul]
  ring

private theorem quadratic {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian)
    (r : ℝ) :
    let V := ((1 + r) • A - (A + r • X)) * A⁻¹
    (Vᴴ * A⁻¹ * V).trace.re =
      r ^ 2 * (A⁻¹.trace.re - 2 * (A⁻¹ * X * A⁻¹).trace.re + energy A X) := by
  have he : (1 + r) • A - (A + r • X) = r • (A - X) := by
    rw [add_smul, one_smul, smul_sub, add_sub_add_left_eq_sub]
  dsimp only
  rw [he, conjTranspose_mul, conjTranspose_smul, star_trivial, conjTranspose_sub,
    ha.inv.isHermitian.eq, ha.isHermitian.eq, hx.eq]
  simp only [energy, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, left ha, right ha,
    one_mul, mul_one, Matrix.mul_assoc, trace_smul, trace_sub, Complex.smul_re,
    Complex.sub_re, smul_eq_mul]
  ring

/-- The trace of an inverse, expanded at the upper node of the scalar inequality.
Here the first variation vanishes. The comparison matrix A + X can be singular. -/
theorem upper {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian)
    (h : (A + X).PosSemidef) (hz : (A⁻¹ * X * A⁻¹).trace.re = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (1 + r) * ((1 - r ^ 2) * (A + r • X)⁻¹.trace.re - A⁻¹.trace.re) ≤
      r ^ 2 * (energy A X - A⁻¹.trace.re) := by
  have he : A + r • X = (1 - r) • A + r • (A + X) := by
    rw [sub_smul, one_smul, smul_add]
    abel
  have hb : (A + r • X).PosDef :=
    he.symm ▸ (ha.smul (sub_pos.mpr hr')).add_posSemidef (h.smul hr)
  have hc : (A + r • X - (1 - r) • A).PosSemidef := by
    rw [he, add_sub_cancel_left]
    exact h.smul hr
  have hh := inv_form ha hb (1 - r) (sub_nonneg.mpr hr'.le) hc
    (((1 + r) • A - (A + r • X)) * A⁻¹)
  have h₁ := expansion ha hb (1 + r)
  have h₂ := quadratic ha hx r
  dsimp only at h₁ h₂
  rw [h₁, h₂, Matrix.mul_add, Matrix.add_mul, left ha, one_mul, mul_smul_comm, smul_mul_assoc,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, hz] at hh
  linarith

private theorem pair {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian) :
    let U := A⁻¹
    let V := A⁻¹ * X * A⁻¹
    ((U - V)ᴴ * (A + X) * (U - V)).trace.re +
      ((U + V)ᴴ * (A - X) * (U + V)).trace.re = 2 * (U.trace.re - energy A X) := by
  dsimp only
  simp only [energy, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, hx.eq,
    ha.inv.isHermitian.eq, add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_assoc,
    left ha, one_mul, mul_one, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re]
  ring

/-- If A ± X are positive semidefinite then the energy is bounded by the
trace of the unperturbed inverse. -/
theorem energy_le {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian)
    (hp : (A + X).PosSemidef) (hm : (A - X).PosSemidef) :
    energy A X ≤ A⁻¹.trace.re := by
  have h := pair ha hx
  dsimp only at h
  linarith [trace_form hp (A⁻¹ - A⁻¹ * X * A⁻¹), trace_form hm (A⁻¹ + A⁻¹ * X * A⁻¹)]

private theorem test {A : Matrix ι ι ℂ} (ha : A.PosDef) (X : Matrix ι ι ℂ) :
    X.trace.re + Xᴴ.trace.re - (Xᴴ * A * X).trace.re ≤ A⁻¹.trace.re := by
  have h := trace_form ha.posSemidef (X - A⁻¹)
  simp only [conjTranspose_sub, ha.inv.isHermitian.eq, sub_mul, mul_sub, left ha,
    Matrix.mul_assoc, right ha, one_mul, mul_one, trace_sub, Complex.sub_re] at h ⊢
  linarith

/-- A lower bound for the mean of the inverse traces at two opposite perturbations. -/
theorem lower {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian)
    (hp : (A + X).PosDef) (hm : (A - X).PosDef) :
    2 * (A⁻¹.trace.re + energy A X) ≤ (A + X)⁻¹.trace.re + (A - X)⁻¹.trace.re := by
  have h := pair ha hx
  dsimp only at h
  have hh := add_le_add (test hp (A⁻¹ - A⁻¹ * X * A⁻¹)) (test hm (A⁻¹ + A⁻¹ * X * A⁻¹))
  simp only [trace_sub, trace_add, trace_conjTranspose, Complex.star_def,
    Complex.conj_re, Complex.sub_re, Complex.add_re] at hh
  linarith

theorem energy_nonneg {A X : Matrix ι ι ℂ} (ha : A.PosDef) (hx : X.IsHermitian) :
    0 ≤ energy A X := by
  have h := trace_form ha.inv.posSemidef (X * A⁻¹)
  rw [conjTranspose_mul, ha.inv.isHermitian.eq, hx.eq, ← Matrix.mul_assoc] at h
  exact h


end

end Reliability.Inverse
