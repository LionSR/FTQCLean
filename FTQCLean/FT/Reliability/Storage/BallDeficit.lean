/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.BallMass

/-!
# The logarithmic deficit of a Hamming ball

Write r = n−2s. When r² ≥ 512 n the logarithm of the inverse fair
mass of the ball of radius s is bounded by 5r²/(4n), even after a
factor four is included in the argument of the logarithm. This factor
will absorb the endpoint loss in Chebyshev extrapolation.
-/

open Real Finset

namespace Reliability.ExactMemory.LocalFaults.Ball

variable {n s : ℕ} {p r : ℝ}

theorem mass_zero (n s : ℕ) : mass n s 0 = 1 := by
  rw [mass, sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro j _ hj
  rw [zero_pow hj, zero_mul, zero_mul]

theorem compare (hs : s ≤ n) (hm : 1 / 2 ≤ mass n s p) :
    log (4 * 2 ^ n / (hammingBallCard 2 n s : ℝ)) ≤ 4 + n * (1 - 2 * p) ^ 2 := by
  have hv : (0 : ℝ) < hammingBallCard 2 n s := by exact_mod_cast hammingBallCard_pos 2 n s
  have h₁ := (pow_le_pow_left₀ (by norm_num) hm 2).trans (mass_sq hs p)
  have he : 4 * (2 : ℝ) ^ n / hammingBallCard 2 n s ≤ 16 * (1 + (1 - 2 * p) ^ 2) ^ n := by
    rw [div_le_iff₀ hv, show 1 + (1 - 2 * p) ^ 2 = 2 * (p ^ 2 + (1 - p) ^ 2) by ring, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h₁
      (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  have he' := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity), log_pow,
    show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at he'
  norm_num only [Nat.cast_ofNat] at he'
  have hl := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hu := log_le_sub_one_of_pos (show 0 < 1 + (1 - 2 * p) ^ 2 by positivity)
  linarith only [he', hl, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]

private theorem bias (hn : (0 : ℝ) < n) (hr : 0 ≤ r) (he : 2 * (s : ℝ) + r = n)
    (hh : 512 * (n : ℝ) ≤ r ^ 2) :
    ∃ p : ℝ, 1 / 2 ≤ mass n s p ∧ (1 - 2 * p) ^ 2 ≤ (17 * r / (16 * n)) ^ 2 := by
  have hs : s ≤ n := by
    exact_mod_cast (show (s : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) s])
  let p := (1 - 17 * r / (16 * n)) / 2
  rcases le_total 0 p with hp | hp
  · have hp' : p < 1 := by
      unfold p
      linarith [show 0 ≤ 17 * r / (16 * n) by positivity]
    refine ⟨p, half_mass hs hp hp' (show 0 ≤ r / (8 * n) by positivity) ?_, ?_⟩
    · unfold p
      field_simp
      nlinarith only [hh, congrArg (· * r) he]
    exact le_of_eq (by unfold p; ring)
  refine ⟨0, by rw [mass_zero]; norm_num, ?_⟩
  apply pow_le_pow_left₀ (by norm_num)
  unfold p at hp
  linarith

theorem deficit (hn : (0 : ℝ) < n) (hr : 0 ≤ r) (he : 2 * (s : ℝ) + r = n)
    (hh : 512 * (n : ℝ) ≤ r ^ 2) :
    log (4 * 2 ^ n / (hammingBallCard 2 n s : ℝ)) ≤ 5 * r ^ 2 / (4 * n) := by
  have hs : s ≤ n := by
    exact_mod_cast (show (s : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) s])
  obtain ⟨p, hm, hp⟩ := bias hn hr he hh
  refine (compare hs hm).trans ((add_le_add_right
    (mul_le_mul_of_nonneg_left hp hn.le) 4).trans ?_)
  field_simp
  nlinarith only [hh, sq_nonneg r, hn]

end Reliability.ExactMemory.LocalFaults.Ball
