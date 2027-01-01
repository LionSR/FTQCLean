/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.AnswerScaling
import FTQCLean.FT.Memory.FailurePrice.SilentScaling

/-!
# How much does a flag save at the same risk target?

Compare the two operational optimizations using exactly the same
rate and the same per-stage budget. With flags one must still
correct every single error, and rejection does not count as a
silent error. A mandatory answer has no rejection option. The
ratio has a closed form throughout the sparse power window.
-/

open Filter Real
open scoped Topology

namespace StabCode.Memory

variable {c u : ℝ} {P D : ℕ → ℝ}

theorem answerRank_power_limit (hv : u < 1)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) ^ 2 * P n ≤ (n : ℝ) ^ u)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + u) * P n ^ 2 ≤ D n ∧
      D n ≤ c * (n : ℝ) ^ (1 + u) * P n ^ 2 ∧ D n < 1) :
    Tendsto (fun n : ℕ => (answerRank n (P n) (D n) : ℝ) / logb 2 n) atTop (𝓝 2) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hv)).comp tendsto_natCast_atTop_atTop
  apply answerRank_limit
  filter_upwards [eventually_ge_atTop 1, hp, hd, ht.eventually (eventually_ge_atTop (16 * c))]
    with n hn hh hb h₀
  obtain ⟨hp, hs⟩ := hh
  obtain ⟨hl, hu, he⟩ := hb
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0 : ℝ) < n := by positivity
  have h₃ : (n : ℝ) ^ u ≤ n := by simpa using rpow_le_rpow_of_exponent_le h₁ hv.le
  refine ⟨hp, ?_, he, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ h₂
    linarith only [hs, h₃]
  · have hc := Nat.choose_le_pow_div (α := ℝ) 3 n
    rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at hc
    have ha : (n.choose 3 : ℝ) * P n ≤ (n : ℝ) ^ (1 + u) := by
      rw [rpow_add h₂, rpow_one]
      linarith only [mul_le_mul_of_nonneg_right hc hp.le,
        mul_le_mul_of_nonneg_left hs h₂.le, show 0 ≤ (n : ℝ) * (n : ℝ) ^ u by positivity]
    linarith only [hl, mul_le_mul_of_nonneg_right ha (sq_nonneg (P n))]
  have ha := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (n : ℝ) ^ (1 + u) by positivity)
  rw [← rpow_add h₂, show 1 - u + (1 + u) = (2 : ℝ) by ring, rpow_two] at ha
  linarith only [hu, mul_le_mul_of_nonneg_right ha (sq_nonneg (P n))]

/-- **Exact ratio of the two optimal costs** at common per-stage
risk `Θ(n^(1+u) p²)` in the specified window, for `0 ≤ u < 1`. -/
theorem flag_ratio_limit (hc : 0 < c) (hu : 0 ≤ u) (hv : u < 1)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) ^ 2 * P n ≤ (n : ℝ) ^ u)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + u) * P n ^ 2 ≤ D n ∧
      D n ≤ c * (n : ℝ) ^ (1 + u) * P n ^ 2 ∧ D n < 1) :
    Tendsto (fun n : ℕ => (protectedRank n (P n) (D n) : ℝ) / answerRank n (P n) (D n))
      atTop (𝓝 (silentCoefficient u / 2)) := by
  have ha := answerRank_power_limit hv hp hd
  simp only [logb] at ha
  have hh := (protectedRank_limit hc hu hv.le hp hd).div ha (by norm_num)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact div_div_div_cancel_right₀ (div_pos (log_pos (by exact_mod_cast hn))
    (log_pos (by norm_num))).ne' _ _

end StabCode.Memory
