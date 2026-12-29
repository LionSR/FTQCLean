/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.BernoulliShift

/-!
# Two-sided estimates for binary relative entropy

The tangent inequality also applies to nonintegral counts, and
has no loss at the endpoints of the comparison. The quadratic bounds
agree to leading order when the excess is small compared with both
the mean and its complement.
-/

open Real

namespace BernoulliShift

variable {p q r n t : ℝ}

private theorem log_ratio_le (hx : 0 < q) (hy : 0 < r) :
    r * (log q - log r) ≤ q - r := by
  rw [← log_div hx.ne' hy.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rwa [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at h

/-- The log likelihood is maximized at the observed frequency.
An arbitrary tilt `q` gives a supporting affine function of the counts. -/
theorem tangent (p : ℝ) (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) (hq' : q < 1)
    (hn : 0 ≤ n) (ht : n * r = t) :
    t * (log q - log p) + (n-t) * (log (1-q) - log (1-p)) ≤ n * divergence p r := by
  have h : r * (log q - log p) + (1-r) * (log (1-q) - log (1-p)) ≤ divergence p r := by
    unfold divergence
    linarith only [log_ratio_le hq hr, log_ratio_le (sub_pos.mpr hq') (sub_pos.mpr hr')]
  rw [← ht]
  linarith only [mul_le_mul_of_nonneg_left h hn]

theorem divergence_nonneg (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1) :
    0 ≤ divergence p r := by
  simpa using tangent p hr hr' hp hp' (by norm_num : (0 : ℝ) ≤ 1) (one_mul r)

theorem slope_lower (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r < 1) :
    (q-p) / (r * (1-p)) ≤ slope p q := by
  have hq := hp.trans_le hpq
  have h₁ := sub_pos.mpr (hqr.trans_lt hr)
  have h₂ := sub_pos.mpr (hpq.trans_lt (hqr.trans_lt hr))
  calc
    _ ≤ (q-p) * (1-p+q) / (q * (1-p)) := by
      have := sub_nonneg.mpr hpq
      have h : q-p ≤ (q-p) * (1-p+q) := le_mul_of_one_le_right this (by linarith)
      gcongr
    _ = (q-p) / q + ((1-p)-(1-q)) / (1-p) := by field_simp; ring
    _ ≤ _ := by
      have h₃ : (q-p) / q ≤ log q - log p := by
        rw [div_le_iff₀ hq]
        linarith only [log_ratio_le hp hq]
      have h₄ : ((1-p)-(1-q)) / (1-p) ≤ log (1-p) - log (1-q) := by
        rw [div_le_iff₀ h₂]
        linarith only [log_ratio_le h₁ h₂]
      unfold slope
      linarith only [h₃,h₄]

/-- Lower counterpart of `divergence_le`. -/
theorem divergence_lower (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1) :
    (r-p)^2 / (2*r*(1-p)) ≤ divergence p r := by
  let f (q : ℝ) := divergence p q - (q-p)^2 / (2*r*(1-p))
  let g (q : ℝ) := slope p q - (q-p) / (r*(1-p))
  have hd (q : ℝ) (hq : q ∈ Set.Icc p r) : HasDerivAt f (g q) q := by
    have h := (((hasDerivAt_id' q).sub_const p).fun_pow 2).div_const (2*r*(1-p))
    apply HasDerivAt.congr_deriv
      ((derivative p (hp.trans_le hq.1) (hq.2.trans_lt hr)).fun_sub h)
    dsimp [g]
    have := sub_pos.mpr (hpr.trans_lt hr)
    have := hp.trans_le hpr
    field_simp
  have hh : MonotoneOn f (Set.Icc p r) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hd q (interior_subset hq)).hasDerivWithinAt)
    (fun _ hq => sub_nonneg.mpr <|
      slope_lower hp (interior_subset hq).1 (interior_subset hq).2 hr)
  have hf := hh (Set.left_mem_Icc.mpr hpr) (Set.right_mem_Icc.mpr hpr) hpr
  have he : f p = 0 := by simp [f,divergence]
  rw [he] at hf
  exact sub_nonneg.mp hf

end BernoulliShift
