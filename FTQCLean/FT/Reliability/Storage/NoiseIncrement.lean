/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/

import QICLean.Analysis.Order.SuperoperatorResolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Comparing the spectra of successive noise registers

On deleting a flag from a purification, the two reduced states are represented
in different spaces. If T is the rectangular matrix of amplitudes on the zero
outcome, the initial and final spectra occur in matrices G ≥ TᴴT and J ≥ TTᴴ.
We compare them at each positive resolvent parameter, allowing both matrices
to have kernels.
-/

open Matrix Finset
open scoped MatrixOrder Matrix ComplexOrder ComplexConjugate

namespace Reliability.NoiseIncrement

noncomputable section

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def den (a : ℝ) (G : Matrix n n ℂ) : Matrix n n ℂ :=
  a • (1 : Matrix n n ℂ) + G

omit [Fintype n] in
private theorem den_pos {G : Matrix n n ℂ} (hG : 0 ≤ G) {a : ℝ} (ha : 0 < a) :
    (den a G).PosDef :=
  (PosDef.one.smul ha).add_posSemidef (nonneg_iff_posSemidef.mp hG)

private theorem push (T : Matrix m n ℂ) {a : ℝ} (ha : 0 < a) :
    T * (den a (Tᴴ * T))⁻¹ = (den a (T * Tᴴ))⁻¹ * T := by
  let : Invertible (den a (Tᴴ * T)) :=
    (den_pos (posSemidef_conjTranspose_mul_self T).nonneg ha).isUnit.invertible
  let : Invertible (den a (T * Tᴴ)) :=
    (den_pos (posSemidef_self_mul_conjTranspose T).nonneg ha).isUnit.invertible
  apply (mul_inv_eq_iff_eq_mul_of_invertible _ _ _).mpr
  rw [Matrix.mul_assoc, show T * den a (Tᴴ * T) = den a (T * Tᴴ) * T by
    simp [den, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
    Matrix.inv_mul_cancel_left_of_invertible]

private theorem ratio_eq {A : Matrix n n ℂ} (hA : 0 ≤ A) {a : ℝ} (ha : 0 < a) :
    (den a A)⁻¹ * A = 1 - a • (den a A)⁻¹ := by
  let : Invertible (den a A) := (den_pos hA ha).isUnit.invertible
  have h := Matrix.inv_mul_of_invertible (den a A)
  conv_lhs at h => rhs; unfold den
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
  exact eq_sub_of_add_eq' h

private theorem ratio_mono {A B : Matrix n n ℂ} (hA : 0 ≤ A) (hle : A ≤ B)
    {a : ℝ} (ha : 0 < a) :
    (den a A)⁻¹ * A ≤ (den a B)⁻¹ * B := by
  rw [ratio_eq hA ha, ratio_eq (hA.trans hle) ha]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left
    (PosDef.inv_le_inv_of_le (den_pos hA ha) (den_pos (hA.trans hle) ha)
      (add_le_add_right hle _)) ha.le) _

/-- Resolvent comparison for different input and output dimensions. Both
marginals may be singular, and the zero-outcome amplitude may have any rank. -/
theorem transfer (T : Matrix m n ℂ) {G : Matrix n n ℂ} {J : Matrix m m ℂ}
    (hG : Tᴴ * T ≤ G) (hJ : T * Tᴴ ≤ J) {a : ℝ} (ha : 0 < a) :
    T * (a • (1 : Matrix n n ℂ) + G)⁻¹ * Tᴴ ≤
      (a • (1 : Matrix m m ℂ) + J)⁻¹ * J := by
  have hp := (posSemidef_conjTranspose_mul_self T).nonneg
  have h := PosDef.inv_le_inv_of_le (den_pos hp ha) (den_pos (hp.trans hG) ha)
    (add_le_add_right hG _)
  have hc := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same T
  rw [Matrix.mul_sub, Matrix.sub_mul] at hc
  refine (Matrix.le_iff.mpr hc).trans ?_
  rw [push T ha, Matrix.mul_assoc]
  exact ratio_mono (posSemidef_self_mul_conjTranspose T).nonneg hJ ha


private theorem diag_inv (x : n → ℝ) (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix n n ℂ) + diagonal (fun k ↦ (x k : ℂ)))⁻¹ =
      diagonal (fun k ↦ (((a + x k)⁻¹ : ℝ) : ℂ)) := by
  apply Matrix.inv_eq_right_inv
  have he : a • (1 : Matrix n n ℂ) = diagonal (fun _ ↦ (a : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he, diagonal_add, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul, mul_inv_cancel₀ (by have := hx k; positivity)]
  simp

omit [Fintype m] [DecidableEq m] in
private theorem diag_test (V : Matrix m n ℂ) (i : m) (q : n → ℝ) :
    ((V * diagonal (fun k ↦ (q k : ℂ)) * Vᴴ) i i).re =
      ∑ k, Complex.normSq (V i k) * q k := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def,
    mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Comparison of the two measures with a single resolvent as test. The matrices
of the reduced states are diagonal in their respective eigenbases. -/
theorem row_resolvent (T : Matrix m n ℂ) (W : Matrix m m ℂ) (i : m)
    {r : n → ℝ} {s : m → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k)
    (hG : Tᴴ * T ≤ diagonal (fun k ↦ (r k : ℂ)))
    (hJ : T * Tᴴ ≤ diagonal (fun k ↦ (s k : ℂ))) {a : ℝ} (ha : 0 < a) :
    ∑ k, Complex.normSq ((W * T) i k) * (a + r k)⁻¹ ≤
      ∑ k, Complex.normSq (W i k) * ((a + s k)⁻¹ * s k) := by
  have h := transfer T hG hJ ha
  rw [diag_inv r hr ha, diag_inv s hs ha, diagonal_mul_diagonal] at h
  simp_rw [← Complex.ofReal_mul] at h
  have hc := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub, Matrix.sub_mul] at hc
  have hd := (Complex.le_def.mp (hc.diag_nonneg (i := i))).1
  rw [Complex.zero_re, Matrix.sub_apply, Complex.sub_re, sub_nonneg] at hd
  rw [← diag_test (W * T) i, ← diag_test W i]
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hd


/-- The factor on a pair of eigenvalues. The logarithm is natural. -/
def weight (s x : ℝ) : ℝ :=
  if x = s then 1 else s * (Real.log x - Real.log s) / (x - s)

private def kernel (s x t : ℝ) : ℝ := s / (s + t * (x - s))

private theorem den_strict {s x t : ℝ} (hs : 0 < s) (hx : 0 < x)
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 0 < s + t * (x - s) := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rcases ht with ⟨hl, hh⟩
  rcases eq_or_lt_of_le hl with h | h
  · rw [← h, zero_mul, add_zero]
    exact hs
  have hp := mul_pos h hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hs.le]

private theorem kernel_int {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    IntervalIntegrable (kernel s x) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  have hc : Continuous (fun t : ℝ ↦ s + t * (x - s)) := by fun_prop
  exact continuousOn_const.div hc.continuousOn fun _ ht ↦ (den_strict hs hx ht).ne'

private theorem weight_eq {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    (∫ t in (0 : ℝ)..1, kernel s x t) = weight s x := by
  by_cases he : x = s
  · subst x
    simp [kernel, weight, hs.ne']
  let F : ℝ → ℝ := fun t ↦ s / (x - s) * Real.log (s + t * (x - s))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (kernel s x t) t := by
    intro t ht
    have hc : HasDerivAt (fun u : ℝ ↦ s + u * (x - s)) (x - s) t := by
      simpa using (((hasDerivAt_id' t).mul_const (x - s)).const_add s)
    have hpos := (den_strict hs hx ht).ne'
    have hneq := sub_ne_zero.mpr he
    have hh := (hc.log hpos).const_mul (s / (x - s))
    convert hh using 1
    unfold kernel
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (kernel_int hs hx)]
  simp [F, weight, he]
  ring

omit [DecidableEq n] in
private theorem integrate {s : ℝ} (hs : 0 < s) {x : n → ℝ} (hx : ∀ k, 0 < x k)
    (b : n → ℝ) :
    (∫ t in (0 : ℝ)..1, ∑ k, b k * kernel s (x k) t) = ∑ k, b k * weight s (x k) := by
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (kernel_int hs (hx k)).const_mul (b k))]
  exact sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, weight_eq hs (hx k)]


omit [DecidableEq n] in
private theorem integrate_sum {s : ℝ} (hs : 0 < s) {x : n → ℝ} (hx : ∀ k, 0 < x k)
    (b : n → ℝ) :
    IntervalIntegrable (fun t ↦ ∑ k, b k * kernel s (x k) t) MeasureTheory.volume 0 1 := by
  convert IntervalIntegrable.sum univ
    (fun k _ ↦ (kernel_int hs (hx k)).const_mul (b k)) using 1
  funext t
  simp

private theorem kernel_shift {s t x : ℝ} (hs : 0 < s) (ht : 0 < t) (ht' : t < 1)
    (hx : 0 < x) :
    kernel s x t = s / t * ((1 - t) * s / t + x)⁻¹ := by
  have h₀ := den_strict hs hx (t := t) (by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨ht.le, ht'.le⟩)
  have h₁ : 0 < (1 - t) * s / t + x := by have := sub_pos.mpr ht'; positivity
  unfold kernel
  field_simp
  ring

/-- The weighted change of basis for a rectangular amplitude between the positive
spectra of the two consecutive flag marginals. No commutation of T and the
marginals is required. The right side after summing over the rows is the
quadratic form given by the derivative of the logarithm. -/
theorem row_weight (T : Matrix m n ℂ) (W : Matrix m m ℂ) (i : m)
    {r : n → ℝ} {s : m → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k)
    (hG : Tᴴ * T ≤ diagonal (fun k ↦ (r k : ℂ)))
    (hJ : T * Tᴴ ≤ diagonal (fun k ↦ (s k : ℂ))) :
    ∑ k, Complex.normSq ((W * T) i k) * weight (s i) (r k) ≤
      ∑ k, Complex.normSq (W i k) * s k * weight (s i) (s k) := by
  rw [← integrate (hs i) hr (fun k ↦ Complex.normSq ((W * T) i k)),
      ← integrate (hs i) hs (fun k ↦ Complex.normSq (W i k) * s k)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (integrate_sum (hs i) hr (fun k ↦ Complex.normSq ((W * T) i k)))
    (integrate_sum (hs i) hs (fun k ↦ Complex.normSq (W i k) * s k)) ?_
  intro t ht
  rcases ht with ⟨h₀, h₁⟩
  have hi := hs i
  have hn := sub_pos.mpr h₁
  have h := mul_le_mul_of_nonneg_left
    (row_resolvent T W i hr hs hG hJ
      (show 0 < (1 - t) * s i / t by positivity)) (show 0 ≤ s i / t by positivity)
  rw [Finset.mul_sum, Finset.mul_sum] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · exact sum_congr rfl fun k _ ↦ by rw [kernel_shift hi h₀ h₁ (hr k)]; ring
  · exact sum_congr rfl fun k _ ↦ by rw [kernel_shift hi h₀ h₁ (hs k)]; ring

/-- Summing the weighted comparison over the spectrum of the later marginal. -/
theorem weighted (T : Matrix m n ℂ) (W : Matrix m m ℂ)
    {r : n → ℝ} {s : m → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k)
    (hG : Tᴴ * T ≤ diagonal (fun k ↦ (r k : ℂ)))
    (hJ : T * Tᴴ ≤ diagonal (fun k ↦ (s k : ℂ))) :
    ∑ i, ∑ k, Complex.normSq ((W * T) i k) * weight (s i) (r k) ≤
      ∑ i, ∑ k, Complex.normSq (W i k) * s k * weight (s i) (s k) :=
  sum_le_sum fun i _ ↦ row_weight T W i hr hs hG hJ

end

end Reliability.NoiseIncrement
