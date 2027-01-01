/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Renyi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rényi entropy loss near unit rate

Holding the order fixed in the converse loses a logarithm at high
rates. We let the order `1 + 1/q` approach one and keep the entropy
deficit explicitly. Short intervals cost at least their duration
times a logarithmic factor. Long intervals cost at least a constant
depending on the split probability `u`.
-/

open Real

namespace KrausFamily

variable {x p q u : ℝ}

/-- Binary Rényi entropy at order `1 + 1/q`, in nats. -/
noncomputable def phasePenalty (q x : ℝ) : ℝ :=
  q * (1 / q * log 2 - phaseMoment ((1 - exp (-x)) / 2) (1 / q))

/-- Lower bound on the entropy loss per time while the probability
of a phase flip is at most `u`. -/
noncomputable def lossSlope (q u : ℝ) : ℝ :=
  (1 / 2 - u) * ((-log u) / (1 + (-log u) / q))

theorem lossSlope_pos (hq : 0 < q) (hu : 0 < u) (hu' : u < 1 / 2) : 0 < lossSlope q u := by
  have hl := neg_pos.mpr (log_neg hu (show u < 1 by linarith))
  have hm := sub_pos.mpr hu'
  unfold lossSlope
  positivity

private theorem loss_moment (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 < q) :
    p * (q * (1 - exp (log p / q))) ≤ q * (1 / q * log 2 - phaseMoment p (1 / q)) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [phaseMoment]
  have hv := sub_pos.mpr hp'
  let z := (1 - p) * exp (log (1 - p) / q) + p * exp (log p / q)
  have hz : 0 < z := by unfold z; positivity
  have he : phaseMoment p (1 / q) = 1 / q * log 2 + log z := by
    unfold phaseMoment z
    rw [log_mul two_ne_zero hv.ne', log_mul two_ne_zero hp.ne', mul_add, mul_add,
      one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div, exp_add, exp_add,
      ← log_exp (log 2 / q), ← log_mul (exp_pos _).ne' hz.ne']
    congr 1
    simp only [log_exp]
    ring
  have ht : exp (log (1 - p) / q) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (log_nonpos hv.le (by linarith)) hq.le)
  rw [he, mul_left_comm p q]
  refine mul_le_mul_of_nonneg_left ?_ hq.le
  have hl := log_le_sub_one_of_pos hz
  unfold z at hl ⊢
  linarith only [hl, mul_le_mul_of_nonneg_left ht hv.le]

private theorem loss_scale {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ -log p)
    (hq : 0 < q) : y / (1 + y / q) ≤ q * (1 - exp (log p / q)) := by
  have he : exp (log p / q) * (1 + y / q) ≤ 1 := by
    have hl : 1 + y / q ≤ exp (-(log p / q)) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [← neg_div, add_comm]
      exact add_le_add (div_le_div_of_nonneg_right hu hq.le) le_rfl
    refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans_eq ?_
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [div_le_iff₀ (by positivity)]
  have hq' : q * (y / q) = y := mul_div_cancel₀ _ hq.ne'
  linarith only [hq', mul_le_mul_of_nonneg_left he hq.le]

private theorem loss_lower (hq : 1 ≤ q) (hu : 0 < u) (hu' : u < 1 / 2) (hx : 0 ≤ x) :
    min (x * lossSlope q u) (u / 3) ≤ phasePenalty q x := by
  let p := (1 - exp (-x)) / 2
  have hp : 0 ≤ p := by
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))) (by norm_num)
  have hp' : p ≤ 1 / 2 := by unfold p; linarith only [exp_pos (-x)]
  have ht : 0 < q := by linarith
  refine le_trans ?_ (loss_moment (p := p) hp (by linarith) ht)
  rcases le_total p u with hm | hm
  · refine (min_le_left _ _).trans ?_
    have hv : x * (1 / 2 - u) ≤ p := by
      have he := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at he
      have h : x * (1 / 2 - p) ≤ p := by unfold p; linarith only [he]
      exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hm) hx) h
    rw [lossSlope, ← mul_assoc]
    rcases hp.eq_or_lt with he | hp
    · have h := mul_nonneg hx (sub_nonneg.mpr hu'.le)
      rw [← he, zero_mul, le_antisymm (hv.trans_eq he.symm) h, zero_mul]
    have hl := neg_pos.mpr (log_neg hu (show u < 1 by linarith))
    exact mul_le_mul hv (loss_scale hl.le (neg_le_neg (log_le_log hp hm)) ht)
      (by positivity) hp.le
  refine (min_le_right _ _).trans ?_
  have hy : log 2 ≤ -log p := by
    rw [le_neg, ← log_inv, ← one_div]
    exact log_le_log (hu.trans_le hm) hp'
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hw : 1 / 3 ≤ log 2 / (1 + log 2 / q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [div_le_self hl.le hq, log_two_gt_d9]
  rw [div_eq_mul_one_div]
  exact mul_le_mul hm (hw.trans (loss_scale hl.le hy ht)) (by norm_num) hp

/-- An affine upper bound on the negative integrated entropy. It retains
the logarithm of the split probability even as the rate tends to one. -/
theorem penalty_affine (hq : 1 ≤ q) (hu : 0 < u) (hu' : u < 1 / 2)
    {b : ℝ} (hb : b ≤ u / 3) (hx : 0 ≤ x) :
    x * -phasePenalty q x ≤ b ^ 2 / (4 * lossSlope q u) + x * -b := by
  have hc := lossSlope_pos (show 0 < q by linarith) hu hu'
  have h := loss_lower hq hu hu' hx
  rcases le_total (x * lossSlope q u) (u / 3) with he | he
  · rw [min_eq_left he] at h
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have ha := mul_le_mul_of_nonneg_left h (mul_nonneg hx hc.le)
    linarith only [ha, sq_nonneg (2 * x * lossSlope q u - b)]
  rw [min_eq_right he] at h
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (neg_le_neg (hb.trans h)) hx)

end KrausFamily
