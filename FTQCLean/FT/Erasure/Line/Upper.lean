/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Zero
import FTQCLean.FT.Erasure.Pattern.SurvivorOrder
import FTQCLean.FT.Noise.TailBounds.BinomialExcess

/-!
# Capacity bounds up to the covering threshold

Compare the actual channel with the zero-capacity channel at trigger
rate 1/(w+1). Each copy pays only the extra surviving fraction. At
sites with fewer incident triggers this difference is smaller than
in the bulk. The argument remains uniform in the burst width.
-/

open Finset Filter PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {m w : ℕ} {p u : ℝ}

/-- Change of a site survival probability under an increase in the trigger rate. -/
theorem power_cost (hu : p ≤ u) (hu' : u ≤ 1) (m : ℕ) :
    (1 - p) ^ m - (1 - u) ^ m ≤ (u - p) * m * (1 - p) ^ (m - 1) := by
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le (1 - p) (1 - u) m)
  rwa [show (1 - p) - (1 - u) = u - p by ring, abs_of_nonneg (sub_nonneg.2 hu),
    abs_of_nonneg (sub_nonneg.2 (hu.trans hu')), abs_of_nonneg (sub_nonneg.2 hu'),
    max_eq_left (sub_le_sub_left hu _)] at h

/-- For u ≤ 1/(w+1), the price of reducing u to p is highest at
sites of full incidence. -/
private theorem power_diff_le (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1)
    (hm : m ≤ w) (h : (w + 1 : ℝ) * u ≤ 1) :
    (1 - p) ^ m - (1 - u) ^ m ≤ (1 - p) ^ w - (1 - u) ^ w := by
  induction w, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ w _ ih =>
    rw [Nat.cast_succ] at h
    have hw : (w + 1 : ℝ) * u ≤ 1 := by linarith
    refine (ih hw).trans ?_
    rw [pow_succ, pow_succ]
    rcases w.eq_zero_or_pos with rfl | hw'
    · simp only [pow_zero]; linarith
    have hq := sub_nonneg.2 (hu.trans hu')
    have hc := mul_le_mul_of_nonneg_left (power_cost hu hu' w) (hp.trans hu)
    have hd := mul_le_mul_of_nonneg_left (show (w : ℝ) * u ≤ 1 - p by linarith)
      (mul_nonneg (sub_nonneg.2 hu) (pow_nonneg hq (w - 1)))
    have he : (1 - p) ^ (w - 1) * (1 - p) = (1 - p) ^ w := by
      rw [← pow_succ, Nat.sub_add_cancel hw']
    linarith only [hc, hd, congrArg ((u - p) * ·) he]

/-- Common survivors per site allowed by comparison to the critical
law, after dropping the two ends. -/
noncomputable def survivalBound (w : ℕ) (p : ℝ) : ℝ :=
  2 * max ((1 - p) ^ w - (1 - 1 / (w + 1 : ℝ)) ^ w) 0

theorem survivalBound_nonneg (w : ℕ) (p : ℝ) : 0 ≤ survivalBound w p :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem survivalBound_le (w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    survivalBound w p ≤ 2 * max (1 - (w + 1 : ℝ) * p) 0 := by
  let u := 1 / (w + 1 : ℝ)
  have hu : u ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  refine mul_le_mul_of_nonneg_left (max_le ?_ (le_max_right _ _)) (by norm_num)
  rcases le_total p u with h | h
  · refine (power_cost h hu w).trans (le_trans
      (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 h) (Nat.cast_nonneg w))
        (pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp))) ?_)
    refine le_trans ?_ (le_max_left _ _)
    have he : u * (w + (1 : ℝ)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  exact le_trans (sub_nonpos.2 (pow_le_pow_left₀ (sub_nonneg.2 hp') (sub_le_sub_left h _) _))
    (le_max_right _ _)

/-- **Near-threshold converse.** A finite bound uniform in both
width and trigger rate. -/
theorem commonBound_survival (n : ℕ) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + survivalBound w p * n) := by
  let u := 1 / (w + 1 : ℝ)
  have he : (w + 1 : ℝ) * u = 1 := mul_div_cancel₀ _ (by positivity)
  have hu : u ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  rcases le_total p u with h | h
  · have hb := commonBound n hw hu he.ge
    have ho (f : Finset (Fin n) → ℝ) (hf : Monotone f) :=
      sum_faultWeight_mono (hf.comp (lost_mono (window n w)))
        (fun _ => hp) (fun _ => h) (fun _ => hu)
    refine (CommonBound.of_upper ho (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) hb).mono ?_
    rw [expected_card, expected_card, ← sum_sub_distrib]
    have hdiff (i : Fin n) :
        rate (window n w) (fun _ => u) i - rate (window n w) (fun _ => p) i ≤
          max ((1 - p) ^ w - (1 - u) ^ w) 0 := by
      rw [rate_uniform _ u rfl, rate_uniform _ p rfl, sub_sub_sub_cancel_left]
      exact le_trans (power_diff_le hp h hu (card_incident i) he.le) (le_max_left _ _)
    have ht := sum_le_sum (s := univ) fun i _ => hdiff i
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ht
    change _ ≤ _ + 2 * max ((1 - p) ^ w - (1 - u) ^ w) 0 * _
    linarith only [ht]
  have h₁ : 1 ≤ (w + 1 : ℝ) * p :=
    he.ge.trans (mul_le_mul_of_nonneg_left h (by positivity))
  exact (commonBound n hw hp' h₁).mono
    (le_add_of_nonneg_right (mul_nonneg (survivalBound_nonneg _ _) (Nat.cast_nonneg _)))

/-- All achievable rates are bounded by twice the excess bulk
survival over the covering threshold. -/
theorem le_survivalBound (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) {R : ℝ}
    (ha : Achievable (fun n => lost (window n w)) (fun _ => faultWeight (fun _ => p)) R) :
    R ≤ survivalBound w p := by
  refine ha.le_of_commonBound (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
    (fun _ => sum_faultWeight _) (b := fun n => 2 * ((w - 1 : ℕ) : ℝ) + survivalBound w p * n)
    (Eventually.of_forall fun n => commonBound_survival n hw hp hp') ?_
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (2 * ((w - 1 : ℕ) : ℝ))).add_const
    (survivalBound w p)
  rw [zero_add] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div, mul_div_cancel_right₀ _ (by positivity)]

/-- For sublinear, possibly oscillating burst widths, any positive
rate forces a uniform margin below the covering threshold. Every
margin strictly smaller than half the rate works eventually. -/
theorem margin_of_achievable {w : ℕ → ℕ} {p : ℕ → ℝ} {R r : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (ha : Achievable (fun n => lost (window n (w n))) (fun n => faultWeight (fun _ => p n)) R)
    (hr : 0 < r) (hr' : 2 * r < R) :
    ∀ᶠ n in atTop, (w n + 1 : ℝ) * p n < 1 - r := by
  let c := (R - 2 * r) / 4
  have hc : 0 < c := by unfold c; linarith
  by_contra hn
  suffices R ≤ 2 * (r + c) by unfold c at this; linarith
  refine ha.le_of_frequent_commonBound
    (fun n => faultWeight_nonneg (fun _ => hp n) (fun _ => hp' n))
    (fun _ => sum_faultWeight _) (by positivity) ?_
  refine ((not_eventually.1 hn).and_eventually
    (hw.and ((hsize.eventually_lt_const hc).and (eventually_gt_atTop 0)))).mono ?_
  rintro n ⟨hn, hw', hsize', hn'⟩
  rw [div_lt_iff₀ (by positivity)] at hsize'
  have ha' : survivalBound (w n) (p n) ≤ 2 * r :=
    (survivalBound_le _ (hp n) (hp' n)).trans
      (mul_le_mul_of_nonneg_left (max_le (by linarith) hr.le) (by norm_num))
  have he : (((w n - 1) : ℕ) : ℝ) ≤ w n := by exact_mod_cast Nat.sub_le _ _
  exact (commonBound_survival n hw' (hp n) (hp' n)).mono
    (by linarith only [he, hsize', mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg n)])

end HazardLoss.Line
