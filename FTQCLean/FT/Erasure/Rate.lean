/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.DegreeProfile

/-!
# Rate ceilings for bounded check weight

The leakage lower bound is affine in the number of logical qubits. Its slope is strictly
positive for `0 < p ≤ 1/2`. Write `γ` for the number of groups per physical qubit. With
single-site groups and the line at `t = 0`, its zero is the rate bound of Delfosse and
Zémor. The line at the local rank cap `t = a` strictly improves that bound when the
incidence density there exceeds the local dimension budget.
-/

open Finset binomialExcess

namespace GroupLoss

/-- Slope of the certified leakage as the number of logical qubits increases. -/
noncomputable def rateSlope (p : ℝ) (w a t : ℕ) : ℝ :=
  let z := (1 - p) ^ (w - 1)
  1 - (1 - 2 * p) / (1 - p) * ((1 - p) ^ w + p * slope t a z * w)

/-- Zero of the normalized leakage bound. The group density is `γ = m/n`. -/
noncomputable def rateCeiling (p : ℝ) (w a t : ℕ) (γ : ℝ) : ℝ :=
  let z := (1 - p) ^ (w - 1)
  1 - (2 * p - (1 - 2 * p) / (1 - p) * p * (t * slope t a z - binomialExcess t a z) * γ) /
    rateSlope p w a t

/-- No division by a zero or negative slope is needed for positive erasure rates. -/
theorem rateSlope_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (w a t : ℕ) :
    0 < rateSlope p w a t := by
  let z := (1 - p) ^ (w - 1)
  have hz : 0 ≤ z := pow_nonneg (by linarith) _
  have hz' : z ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h := short_row_bonus hp.le (by linarith) (Nat.zero_le w) (slope_mem hz hz' t a).2
  simp only [Nat.cast_zero, sub_zero, pow_zero] at h
  have h₀ : 0 ≤ (1 - 2 * p) / (1 - p) := div_nonneg (by linarith) (by linarith)
  have h₁ : (1 - 2 * p) / (1 - p) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  exact sub_pos.2 ((mul_le_mul_of_nonneg_left h h₀).trans_lt (by rwa [mul_one]))

/-- The unnormalized bound with no loss of precision when the rate is above the ceiling. -/
theorem rate_identity {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (w a t : ℕ)
    {n k r m γ : ℝ} (hk : r + k = n) (hm : γ * n = m) :
    2 * p * n - r + (1 - 2 * p) / (1 - p) * checkFloor p w a t r m =
      rateSlope p w a t * (k - rateCeiling p w a t γ * n) := by
  let A := rateSlope p w a t
  have hA : A ≠ 0 := (rateSlope_pos hp hp' w a t).ne'
  have he (x : ℝ) : A * (k - (1 - x / A) * n) = A * (k - n) + x * n := by
    field_simp
    ring
  dsimp only [rateCeiling]
  rw [he, ← hm, show k = n - r by linarith]
  unfold A rateSlope checkFloor
  ring

/-- Delfosse–Zémor, arXiv:1205.7036, Theorem 3.8, in its explicit rate form. -/
noncomputable def delfosseZemor (p : ℝ) (w : ℕ) : ℝ :=
  (1 - 2 * p) * (1 - (1 - p) ^ (w - 1)) / (1 - (1 - 2 * p) * (1 - p) ^ (w - 1))

private theorem slope_no_trials {a : ℕ} (ha : 0 < a) (z : ℝ) :
    binomialExcess.slope 0 a z = 0 := by
  rw [binomialExcess.slope, eq_zero_of_le (show 0 + 1 ≤ a from ha),
    eq_zero_of_le (Nat.zero_le a), sub_zero]

private theorem slope_zero_line {p : ℝ} (hp' : p ≤ 1 / 2) {w a : ℕ}
    (hw : 0 < w) (ha : 0 < a) :
    rateSlope p w a 0 = 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) := by
  have he : (1 - p) ^ w = (1 - p) ^ (w - 1) * (1 - p) := by
    rw [← pow_succ, Nat.sub_add_cancel hw]
  simp only [rateSlope, slope_no_trials ha, mul_zero, zero_mul, add_zero]
  rw [he, mul_comm ((1 - p) ^ (w - 1)), ← mul_assoc,
    div_mul_cancel₀ _ (by linarith : 1 - p ≠ 0)]

/-- The line through zero trials counts exactly the surviving generators of the
Delfosse–Zémor bound. -/
theorem rateCeiling_zero {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w a : ℕ}
    (hw : 0 < w) (ha : 0 < a) (γ : ℝ) :
    rateCeiling p w a 0 γ = delfosseZemor p w := by
  have h := rateSlope_pos hp hp' w a 0
  rw [slope_zero_line hp' hw ha] at h
  simp only [rateCeiling, Nat.cast_zero, zero_mul, eq_zero_of_le (Nat.zero_le a),
    sub_zero, mul_zero, slope_zero_line hp' hw ha, delfosseZemor]
  field_simp
  ring

/-- **Strict improvement criterion.** The `t = a` ceiling is strictly below the
Delfosse–Zémor value whenever `w (1 - R_DZ) > a γ`. For one qubit per flag this
criterion reads `w (1 - R_DZ) > 2`. -/
theorem rateCeiling_lt_delfosseZemor {p γ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    {w a : ℕ} (hw : 0 < w) (ha : 0 < a)
    (h : a * γ < w * (1 - delfosseZemor p w)) :
    rateCeiling p w a a γ < delfosseZemor p w := by
  let A := rateSlope p w a 0
  let C := (1 - 2 * p) / (1 - p) * p * ((1 - p) ^ (w - 1)) ^ (a + 1)
  have hA : 0 < A := rateSlope_pos hp hp'.le w a 0
  have hC : 0 < C := by
    have h₀ : 0 < 1 - 2 * p := by linarith
    have h₁ : 0 < 1 - p := by linarith
    unfold C
    positivity
  have hs : rateSlope p w a a = A - C * w := by
    simp only [A, C, rateSlope, slope_threshold, slope_no_trials ha]
    ring
  have hB : 0 < A - C * w := hs ▸ rateSlope_pos hp hp'.le w a a
  have hdz : delfosseZemor p w = 1 - 2 * p / A := by
    rw [← rateCeiling_zero hp hp'.le hw ha γ]
    simp [rateCeiling, eq_zero_of_le (Nat.zero_le a), A]
  rw [hdz, sub_sub_cancel, ← mul_div_assoc, lt_div_iff₀ hA] at h
  rw [hdz]
  have he : rateCeiling p w a a γ = 1 - (2 * p - C * a * γ) / (A - C * w) := by
    simp only [rateCeiling, slope_threshold, threshold, hs, C]
    ring
  rw [he, sub_lt_sub_iff_left, div_lt_div_iff₀ hA hB]
  linarith only [mul_lt_mul_of_pos_left h hC]

end GroupLoss
