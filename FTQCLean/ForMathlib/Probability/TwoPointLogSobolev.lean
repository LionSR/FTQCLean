/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue


/-!
# Gross' two-point log-Sobolev inequality

For the uniform measure on two points, the entropy of `f²` is controlled by the Dirichlet form:
`Φ(a², b²) ≤ (a - b)²/2`, where `Φ(u, v) = (u log u + v log v)/2 - m log m`, `m = (u + v)/2`.
This is the one-dimensional case of the log-Sobolev inequality on the hypercube.

Proof: reduce to `a, b ≥ 0` and, by homogeneity, to `a² + b² = 2`. Writing `a² = 1 + s`,
`b² = 1 - s`, the claim is `F(s) = 1 - √(1-s²) - ((1+s) log(1+s) + (1-s) log(1-s))/2 ≥ 0` for
`s ∈ [0, 1]`. `F(0) = 0` and `F' = G = s/√(1-s²) - artanh s`, which is nonnegative because
`G(0) = 0` and `G'(s) = (1 - w)/w³ ≥ 0` with `w = √(1-s²)`.

## Main results

* `LogSobolev.F_nonneg`, `LogSobolev.G_nonneg`: the calculus inequalities.
* `LogSobolev.two_point`: `Φ(a², b²) ≤ (a - b)²/2`.
-/

open Real Set

namespace LogSobolev

/-- `G(s) = s/√(1-s²) - (log(1+s) - log(1-s))/2`, the derivative of the gap function. -/
noncomputable def G (s : ℝ) : ℝ := s / √(1 - s ^ 2) - (log (1 + s) - log (1 - s)) / 2

lemma hasDerivAt_sqrt_one_sub {s : ℝ} (hs : s ^ 2 < 1) :
    HasDerivAt (fun s => √(1 - s ^ 2)) (-s / √(1 - s ^ 2)) s := by
  have h : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have hw : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h2 := h.sqrt (by linarith)
  convert h2 using 1
  field_simp

lemma G_nonneg {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 ≤ G s := by
  have hmono : MonotoneOn G (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro x hx
      have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have h3 : 0 < 1 - x := by linarith [hx.2]
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.sub (ContinuousAt.div continuousAt_id ?_ (Real.sqrt_pos.mpr h1).ne') ?_
      · exact (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
      · refine ContinuousAt.div_const (ContinuousAt.sub ?_ ?_) 2
        · exact (continuousAt_log h2.ne').comp (continuous_const.add continuous_id).continuousAt
        · exact (continuousAt_log h3.ne').comp (continuous_const.sub continuous_id).continuousAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have h3 : 0 < 1 - x := by linarith [hx.2]
      have hw := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 - x ^ 2)
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.sub (DifferentiableAt.div differentiableAt_id
        (hasDerivAt_sqrt_one_sub h1).differentiableAt hw.ne') ?_
      refine DifferentiableAt.div_const (DifferentiableAt.sub ?_ ?_) 2
      · exact (differentiableAt_log h2.ne').comp x
          ((differentiableAt_const _).add differentiableAt_id)
      · exact (differentiableAt_log h3.ne').comp x
          ((differentiableAt_const _).sub differentiableAt_id)
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have h3 : 0 < 1 - x := by linarith [hx.2]
      set w := √(1 - x ^ 2)
      have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
      have hw2 : w ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
      have hw1 : w ≤ 1 := by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hd : HasDerivAt G ((1 * w - x * (-x / w)) / w ^ 2 -
          (1 / (1 + x) - (-1) / (1 - x)) / 2) x := by
        have hp : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h2.ne'
        have hm : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - x)) x := by
          simpa using ((hasDerivAt_id x).const_sub 1).log h3.ne'
        exact ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_sub h1) hw.ne').sub
          ((hp.sub hm).div_const 2)
      rw [hd.deriv]
      have e : (1 * w - x * (-x / w)) / w ^ 2 - (1 / (1 + x) - (-1) / (1 - x)) / 2 =
          (1 - w) / w ^ 3 := by
        field_simp
        have : (1 + x) * (1 - x) = w ^ 2 := by rw [hw2]; ring
        nlinarith [this]
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
  have h0 : G 0 = 0 := by simp [G]
  rw [← h0]
  exact hmono ⟨le_refl 0, by norm_num⟩ hs hs.1

/-- The gap `F(s) = 1 - √(1-s²) - ((1+s) log(1+s) + (1-s) log(1-s))/2`. -/
noncomputable def F (s : ℝ) : ℝ :=
  1 - √(1 - s ^ 2) - ((1 + s) * log (1 + s) + (1 - s) * log (1 - s)) / 2

lemma F_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ F s := by
  have hmono : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · refine Continuous.continuousOn ?_
      refine Continuous.sub (continuous_const.sub
        (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))) ?_
      refine Continuous.div_const (Continuous.add ?_ ?_) 2
      · exact continuous_mul_log.comp (continuous_const.add continuous_id)
      · exact continuous_mul_log.comp (continuous_const.sub continuous_id)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_F hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_F hx).deriv]
      exact G_nonneg ⟨hx.1.le, hx.2⟩
  have h0 : F 0 = 0 := by simp [F]
  rw [← h0]
  exact hmono ⟨le_refl 0, by norm_num⟩ hs hs.1
where
  hasDerivAt_F {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (G x) x := by
    have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
    have h3 : 0 < 1 - x := by linarith [hx.2]
    have hw := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 - x ^ 2)
    have hA : HasDerivAt (fun s : ℝ => (1 + s) * log (1 + s)) (log (1 + x) + 1) x := by
      have hl : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
        simpa using (hasDerivAt_id' x).const_add 1
      have := hl.mul (hl.log h2.ne')
      convert this using 1
      rw [one_mul, mul_one_div_cancel h2.ne']
    have hB : HasDerivAt (fun s : ℝ => (1 - s) * log (1 - s)) (-log (1 - x) - 1) x := by
      have hl : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      have := hl.mul (hl.log h3.ne')
      convert this using 1
      field_simp; ring
    have := ((hasDerivAt_sqrt_one_sub h1).const_sub 1).sub ((hA.add hB).div_const 2)
    convert this using 1 <;> first | (funext y; rfl) | (rw [G]; ring)

/-- The two-point entropy `Φ(u, v) = (u log u + v log v)/2 - m log m`, `m = (u + v)/2`. -/
noncomputable def Φ (u v : ℝ) : ℝ :=
  (u * log u + v * log v) / 2 - (u + v) / 2 * log ((u + v) / 2)

lemma two_point_normalized {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ^ 2 + q ^ 2 = 2) :
    (p ^ 2 * log (p ^ 2) + q ^ 2 * log (q ^ 2)) / 2 ≤ (p - q) ^ 2 / 2 := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 = 2 → 1 ≤ x ^ 2 →
      (x ^ 2 * log (x ^ 2) + y ^ 2 * log (y ^ 2)) / 2 ≤ (x - y) ^ 2 / 2 := by
    intro x y hx hy hxy h1
    have hF := F_nonneg (s := x ^ 2 - 1) ⟨by linarith, by nlinarith⟩
    simp only [F] at hF
    have e1 : 1 + (x ^ 2 - 1) = x ^ 2 := by ring
    have e2 : 1 - (x ^ 2 - 1) = y ^ 2 := by linarith
    have e3 : √(1 - (x ^ 2 - 1) ^ 2) = x * y := by
      rw [show 1 - (x ^ 2 - 1) ^ 2 = (x * y) ^ 2 by nlinarith, Real.sqrt_sq (mul_nonneg hx hy)]
    rw [e1, e2, e3] at hF
    nlinarith
  rcases le_total 1 (p ^ 2) with h1 | h1
  · exact key p q hp hq h h1
  · have := key q p hq hp (by linarith) (by linarith)
    rw [add_comm (q ^ 2 * _)] at this
    calc _ ≤ (q - p) ^ 2 / 2 := this
      _ = (p - q) ^ 2 / 2 := by ring

lemma mul_log_mul {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    c * t * log (c * t) = c * t * log c + c * (t * log t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [Real.log_mul hc.ne' ht.ne']; ring

/-- **Gross' two-point log-Sobolev inequality**: `Φ(a², b²) ≤ (a - b)²/2`. -/
theorem two_point (a b : ℝ) : Φ (a ^ 2) (b ^ 2) ≤ (a - b) ^ 2 / 2 := by
  set x := |a|; set y := |b|
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hxa : a ^ 2 = x ^ 2 := (sq_abs a).symm
  have hyb : b ^ 2 = y ^ 2 := (sq_abs b).symm
  have hxy : (x - y) ^ 2 ≤ (a - b) ^ 2 := by
    rw [← sq_abs (a - b)]
    have := abs_abs_sub_abs_le_abs_sub a b
    nlinarith [abs_nonneg (x - y), sq_abs (x - y)]
  rw [hxa, hyb]
  refine le_trans ?_ (div_le_div_of_nonneg_right hxy (by norm_num))
  set c := (x ^ 2 + y ^ 2) / 2
  rcases (show 0 ≤ c by positivity).eq_or_lt with hc | hc
  · have hs0 : x ^ 2 + y ^ 2 = 0 := by simp only [c] at hc; linarith
    have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    simp [Φ, hx0, hy0]
  set p := x / √c; set q := y / √c
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hsc2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hp : 0 ≤ p := div_nonneg hx hsc.le
  have hq : 0 ≤ q := div_nonneg hy hsc.le
  have hxp : x ^ 2 = c * p ^ 2 := by simp only [p]; field_simp; rw [hsc2]
  have hyq : y ^ 2 = c * q ^ 2 := by simp only [q]; field_simp; rw [hsc2]
  have hpq : p ^ 2 + q ^ 2 = 2 := by
    have : c * (p ^ 2 + q ^ 2) = c * 2 := by simp only [c] at hxp hyq ⊢; nlinarith
    exact mul_left_cancel₀ hc.ne' this
  have hdiff : (x - y) ^ 2 = c * (p - q) ^ 2 := by
    have : x = √c * p := by simp only [p]; field_simp
    have h2 : y = √c * q := by simp only [q]; field_simp
    rw [this, h2, show (√c * p - √c * q) ^ 2 = √c ^ 2 * (p - q) ^ 2 by ring, hsc2]
  have hΦ : Φ (x ^ 2) (y ^ 2) = c * ((p ^ 2 * log (p ^ 2) + q ^ 2 * log (q ^ 2)) / 2) := by
    simp only [Φ]
    rw [hxp, hyq, mul_log_mul hc (sq_nonneg p), mul_log_mul hc (sq_nonneg q)]
    have e : (c * p ^ 2 + c * q ^ 2) / 2 = c := by rw [← mul_add, hpq]; ring
    rw [e]
    linear_combination (c * log c / 2) * hpq
  rw [hΦ, hdiff, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (two_point_normalized hp hq hpq) hc.le

end LogSobolev
