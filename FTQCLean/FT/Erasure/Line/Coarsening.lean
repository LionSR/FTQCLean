/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Repetition
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A width-independent repetition gain

Assume a margin 4/D from the covering threshold. Use spacing
ℓ = 1 + ⌊w/D⌋. Rounding the window width up to a multiple of ℓ costs
at most 2/D in the margin. The coarse width d is now bounded by D.
A length-Dd repetition block therefore has a uniform positive gain.
-/

open Real RunAvoidance

namespace HazardLoss.Line

variable {w d D : ℕ} {p : ℝ}

/-- Preserve half of the margin under integer rounding. -/
theorem exists_spacing (hw : 0 < w) (hp : 0 ≤ p)
    (h : 4 ≤ D * (1 - (w + 1 : ℝ) * p)) :
    ∃ d ℓ : ℕ, 0 < d ∧ d ≤ D ∧ ℓ ≤ 2 * w ∧ w ≤ d * ℓ ∧
      2 ≤ D * (1 - (d + 1 : ℝ) * (1 - (1 - p) ^ ℓ)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro hd; simp [hd] at h; linarith)
  have hδ : 0 < 1 - (w + 1 : ℝ) * p := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) h) (Nat.cast_nonneg _)
  have hp' : p < 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hp]
  let ℓ := w / D + 1
  let d := (w - 1) / ℓ + 1
  have hℓ : 0 < ℓ := Nat.succ_pos _
  have hd : d ≤ D := by
    have he := Nat.lt_mul_div_succ w hD
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hℓ).2 (by unfold ℓ; omega))
  have h₁ : w ≤ d * ℓ := by
    have := (Nat.div_lt_iff_lt_mul hℓ).1 (show (w - 1) / ℓ < d by unfold d; omega)
    omega
  refine ⟨d, ℓ, Nat.succ_pos _, hd, ?_, h₁, ?_⟩
  · have := Nat.div_le_self w D
    unfold ℓ
    omega
  have hx : (d + 1 : ℝ) * ℓ ≤ (w + 1 : ℝ) + 2 * ((w / D : ℕ) : ℝ) := by
    have ha := Nat.div_mul_le_self (w - 1) ℓ
    have hb : (d + 1) * ℓ ≤ w + 1 + 2 * (w / D) := by
      unfold d
      rw [Nat.add_mul, Nat.add_mul, one_mul]
      unfold ℓ at *
      omega
    exact_mod_cast hb
  have hy : 1 - (1 - p) ^ ℓ ≤ ℓ * p := by
    have hz := one_add_mul_le_pow (show -2 ≤ -p by linarith) ℓ
    rw [← sub_eq_add_neg] at hz
    linarith
  have ha : ((w / D : ℕ) : ℝ) * D ≤ w := by exact_mod_cast Nat.div_mul_le_self w D
  linarith only [h, hδ, hp, mul_le_mul_of_nonneg_right ha hp,
    mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ D * (d + (1 : ℝ)) by positivity),
    mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ D * p by positivity)]

/-- The renewal bound has a uniform prefactor because d·p/(1−p) ≤ 1. -/
theorem gain_lower (hd : 0 < d) (hp : 0 ≤ p)
    (h : 2 ≤ D * (1 - (d + 1 : ℝ) * p)) :
    exp (-(D + 1 : ℝ)) / 2 ≤ repetitionGain d p (D * d) := by
  have hδ : 0 < 1 - (d + 1 : ℝ) * p := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) h) (Nat.cast_nonneg _)
  have hq : 0 < 1 - p := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hp]
  let t := p / (1 - p)
  have ht : 0 ≤ t := div_nonneg hp hq.le
  have hdt : (d : ℝ) * t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ hq]
    linarith
  have hD : (D : ℝ) * (d * t - 1) ≤ -2 := by
    have he : 1 - (d * t : ℝ) = (1 - (d + 1 : ℝ) * p) / (1 - p) := by
      unfold t
      field_simp
      ring
    have hb := le_div_self hδ.le hq (sub_le_self _ hp)
    rw [← he] at hb
    linarith only [h, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) D)]
  have ha : (d * t) ^ D ≤ exp (-2) := by
    calc
      _ ≤ exp (d * t - 1) ^ D :=
        pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (d * t - 1)]) _
      _ ≤ _ := by rw [← exp_natCast_mul]; exact exp_le_exp.2 hD
  have hb : (1 + t) ^ d ≤ exp 1 := by
    calc
      _ ≤ exp t ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp t]) _
      _ ≤ _ := by rw [← exp_natCast_mul]; exact exp_le_exp.2 hdt
  have hc : mass d t (D * d + d - 1) ≤ 1 / 2 := by
    refine (decay hd ht hdt D (by omega : D * d ≤ D * d + d - 1)).trans ?_
    refine le_trans (mul_le_mul ha ((pow_le_pow_right₀ (by linarith : 1 ≤ 1 + t)
      (Nat.sub_le _ _)).trans hb) (by positivity) (exp_pos _).le) ?_
    rw [← exp_add, show (-2 : ℝ) + 1 = -1 by norm_num, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have hq' : exp (-1) ≤ (1 - p) ^ d := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (pow_pos hq _), ← inv_pow]
    rwa [show (1 - p)⁻¹ = 1 + t by unfold t; field_simp; ring]
  have hs : exp (-(D + 1 : ℝ)) ≤ (1 - p) ^ (D * d + d - 1) := by
    rw [show -(D + 1 : ℝ) = ((D + 1 : ℕ) : ℝ) * (-1) by push_cast; ring, exp_natCast_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le hq' _).trans ?_
    rw [← pow_mul, Nat.mul_comm d, Nat.succ_mul]
    exact pow_le_pow_of_le_one hq.le (sub_le_self _ hp) (Nat.sub_le _ _)
  unfold repetitionGain
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul (by linarith only [hc] : 1 / 2 ≤ 1 - mass d t (D * d + d - 1))
    hs (exp_pos _).le (by linarith only [hc])

end HazardLoss.Line
