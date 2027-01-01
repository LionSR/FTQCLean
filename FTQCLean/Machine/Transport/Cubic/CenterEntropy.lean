/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CenterMoment

/-!
# The price of choosing an output profile after the experiment

An exponential tilt of the binary volume absorbs the entire placement
overhead into one quarter of the spatial work. This estimate is uniform
in the number of available atoms, the distance and the grid scale.
-/

open Real

namespace AtomArray.Transport.PhaseNoise.Feedback

/-- Odds of omitting a proposed letter versus including it. -/
noncomputable def centerOdds (t : ℕ) : ℝ := 64 * ((2 : ℝ) ^ t) ^ 3

theorem one_le_centerOdds (t : ℕ) : 1 ≤ centerOdds t :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

/-- Price only the `N` letters actually inspected on one history.
Even a history using no pulses and hence no letters is allowed. -/
theorem center_price (t M L s : ℕ) {N r : ℕ}
    (hN : N ≤ M * (4 * 2 ^ t) ^ 2) (hr : r ≤ L * s) :
    (1 + (centerOdds t)⁻¹) ^ N * centerOdds t ^ r ≤ exp (centerWork t M L s / 4) := by
  let a := (2 : ℝ) ^ t
  let z := 64 * a ^ 3
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hz : 1 ≤ z := one_le_centerOdds t
  have hz' := zero_lt_one.trans_le hz
  have hc : log z ≤ 8 * a := by
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold z
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num
    linarith only [ha, h₂, log_le_sub_one_of_pos ha']
  let n := M * (4 * 2 ^ t) ^ 2
  have hv : n * z⁻¹ = (M : ℝ) / (4 * a) := by
    unfold z n a
    push_cast
    field_simp
    ring
  have he : 1 + z⁻¹ ≤ exp z⁻¹ := by rw [add_comm]; exact add_one_le_exp _
  refine (mul_le_mul (le_trans (pow_le_pow_right₀
    (le_add_of_nonneg_right (by positivity : 0 ≤ z⁻¹)) hN)
    (pow_le_pow_left₀ (by positivity) he n)) (pow_le_pow_right₀ hz hr)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_natCast_mul, hv, ← exp_log (by positivity : 0 < z ^ (L * s)), log_pow,
    ← exp_add, exp_le_exp, Nat.cast_mul]
  change (M : ℝ) / (4 * a) + L * s * log z ≤ (M / a + L * (32 * s * a)) / 4
  rw [show (M : ℝ) / (4 * a) = (M / a) / 4 by ring]
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (L : ℝ) * s)]

/-- The same price also bounds the exact count for a fixed horizon. -/
theorem center_entropy (t M s : ℕ) {L : ℕ} (hL : 0 < L) :
    (hammingBallCard 2 (M * (4 * 2 ^ t) ^ 2) s : ℝ) ≤ exp (centerWork t M L s / 4) := by
  let z := centerOdds t
  let N := M * (4 * 2 ^ t) ^ 2
  have hz : 1 ≤ z := one_le_centerOdds t
  have hz' := zero_lt_one.trans_le hz
  have h : (hammingBallCard 2 N s : ℝ) * (z⁻¹) ^ s ≤ (1 + z⁻¹) ^ N := by
    simpa using hammingBallCard_mul_pow_le 2 N s (inv_nonneg.mpr hz'.le)
      (inv_le_one_of_one_le₀ hz)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  exact h.trans (center_price t M L s le_rfl (by simpa using Nat.mul_le_mul_right s hL))

end AtomArray.Transport.PhaseNoise.Feedback
