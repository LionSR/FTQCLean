/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-!
# Entropy remaining after a binary pure-state observation

When the prior is (p, 1-p), the smaller eigenvalue y of the average
output is fixed by its determinant. A squared overlap c² multiplies
the upper bound on the conditional entropy. We use natural logarithms.
-/

open Real Set

namespace Reliability.PhaseEntropy

noncomputable section

private def slope (x : ℝ) := x * negMulLog x - (1 - x) * negMulLog (1 - x)

private theorem slope_deriv {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt slope (2 * binEntropy x - 1) x := by
  have hn := sub_pos.mpr hx'
  have ha := hasDerivAt_id' x
  have hb := (hasDerivAt_const x (1 : ℝ)).sub ha
  have hg := (hasDerivAt_negMulLog hn.ne').comp x hb
  convert (ha.mul (hasDerivAt_negMulLog hx.ne')).sub (hb.mul hg) using 1
  · rfl
  simp only [Function.comp_apply, Pi.sub_apply, binEntropy, log_inv, negMulLog]
  ring

private theorem slope_nonpos {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2⁻¹) : slope p ≤ 0 := by
  have h : ConvexOn ℝ (Icc 0 2⁻¹) slope := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 2⁻¹) ?_ ?_ ?_
    · unfold slope
      fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      exact (slope_deriv hx.1 (hx.2.trans (by norm_num))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(slope_deriv hx.1 (hx.2.trans (by norm_num))).deriv,
      (slope_deriv hy.1 (hy.2.trans (by norm_num))).deriv]
    have he := binEntropy_strictMonoOn.monotoneOn
      (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
    linarith
  have hm := h.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by linarith)
  have he : slope 2⁻¹ = 0 := by
    unfold slope
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, sub_self]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, he,
    show (1 - 2 * p) * 0 + 2 * p * 2⁻¹ = p by ring] at hm
  simpa [show slope 0 = 0 by simp [slope]] using hm

private def ratio (x : ℝ) := binEntropy x / (x * (1 - x))

private theorem ratio_deriv {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt ratio (slope x / (x * (1 - x)) ^ 2) x := by
  have hn := sub_pos.mpr hx'
  have ha := hasDerivAt_id' x
  have hb := (hasDerivAt_const x (1 : ℝ)).sub ha
  convert (hasDerivAt_binEntropy hx.ne' hx'.ne).div (ha.mul hb) (mul_pos hx hn).ne' using 1
  · rfl
  simp only [slope, Pi.sub_apply, Pi.mul_apply, binEntropy, log_inv, negMulLog]
  ring

/-- Binary entropy divided by the Bernoulli variance decreases to the midpoint. -/
theorem ratio_le {y p : ℝ} (hy : 0 < y) (hyp : y ≤ p) (hp : p ≤ 2⁻¹) :
    binEntropy p / (p * (1 - p)) ≤ binEntropy y / (y * (1 - y)) := by
  have hc : ∀ x ∈ Icc y p, HasDerivAt ratio (slope x / (x * (1 - x)) ^ 2) x := by
    intro x hx
    exact ratio_deriv (hy.trans_le hx.1) (hx.2.trans_lt (hp.trans_lt (by norm_num)))
  have ha : AntitoneOn ratio (Icc y p) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y p) ?_ ?_ ?_
    · exact fun x hx ↦ (hc x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hc x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hm := interior_subset hx
    rw [(hc x hm).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (slope_nonpos (hy.le.trans hm.1) (hm.2.trans hp)) (sq_nonneg _)
  exact ha (left_mem_Icc.mpr hyp) (right_mem_Icc.mpr hyp) hyp

/-- The measured letter is distributed with smaller probability p. If
the absolute overlap of the two output vectors is c, the smaller
eigenvalue y of the average output obeys the determinant identity hd. -/
theorem remaining {y p c : ℝ} (hy : 0 ≤ y) (hyp : y ≤ 2⁻¹) (hp : 0 ≤ p)
    (hp' : p ≤ 2⁻¹) (hd : y * (1 - y) = (1 - c ^ 2) * (p * (1 - p))) :
    binEntropy p - binEntropy y ≤ c ^ 2 * binEntropy p := by
  have hpv : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  have hle : y ≤ p := by
    by_contra! h
    nlinarith [mul_nonneg (sq_nonneg c) hpv, mul_pos (sub_pos.mpr h)
      (show 0 < 1 - p - y by linarith)]
  rcases hp.eq_or_lt with h | hp
  · rw [← h, show y = 0 by linarith]
    simp
  have hpv' : 0 < p * (1 - p) := mul_pos hp (by linarith)
  rcases hy.eq_or_lt with h | hy
  · rw [← h, zero_mul] at hd
    have he := (mul_eq_zero.mp hd.symm).resolve_right hpv'.ne'
    rw [← h, binEntropy_zero, sub_zero, show c ^ 2 = 1 by linarith, one_mul]
  have hi := (div_le_div_iff₀ hpv' (mul_pos hy (show 0 < 1 - y by linarith))).mp
    (ratio_le hy hle hp')
  rw [hd, ← mul_assoc, mul_comm _ (p * (1 - p)), mul_comm (binEntropy y)] at hi
  have := le_of_mul_le_mul_left hi hpv'
  linarith

end

end Reliability.PhaseEntropy
