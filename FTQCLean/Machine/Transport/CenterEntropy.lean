/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CenterMoment

/-!
# The price of choosing an output profile after the experiment

An exponential tilt of the binary volume absorbs the entire placement
overhead into one quarter of the spatial work. This estimate is uniform
in the number of available atoms, the distance and the grid scale.
-/

open Real

namespace AtomArray.Transport.PhaseNoise.Feedback

/-- Each allowed launch contributes a small fixed weight. The cost of
using a letter is paid from the localized part of the work. -/
theorem center_entropy (t M s : ℕ) {L : ℕ} (hL : 0 < L) :
    (hammingBallCard 2 (M * (4 * 2 ^ t) ^ 2) s : ℝ) ≤ exp (centerWork t M L s / 4) := by
  let N := M * (4 * 2 ^ t) ^ 2
  let a := (2 : ℝ) ^ t
  let z := 64 * a ^ 3
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have hz' := zero_lt_one.trans_le hz
  have h : (hammingBallCard 2 N s : ℝ) * (z⁻¹) ^ s ≤ (1 + z⁻¹) ^ N := by
    simpa using hammingBallCard_mul_pow_le 2 N s (inv_nonneg.mpr hz'.le)
      (inv_le_one_of_one_le₀ hz)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  have hc : log z ≤ 8 * (L : ℝ) * a := by
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold z
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num
    linarith only [le_mul_of_one_le_left ha'.le hl, ha, h₂, log_le_sub_one_of_pos ha']
  have hv : N * z⁻¹ = (M : ℝ) / (4 * a) := by
    unfold z N a
    push_cast
    field_simp
    ring
  have he : 1 + z⁻¹ ≤ exp z⁻¹ := by rw [add_comm]; exact add_one_le_exp _
  refine (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he N)
    (by positivity))).trans ?_
  rw [← exp_natCast_mul, hv, ← exp_log (by positivity : 0 < z ^ s), log_pow, ← exp_add, exp_le_exp]
  change (M : ℝ) / (4 * a) + s * log z ≤ (M / a + L * (32 * s * a)) / 4
  rw [show (M : ℝ) / (4 * a) = (M / a) / 4 by ring]
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) s)]

end AtomArray.Transport.PhaseNoise.Feedback
