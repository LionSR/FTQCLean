/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ExponentialDeficit
import FTQCLean.Stabilizer.Hilbert.Preparation.SpreadEnergy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From syndrome-band tails to energy

When each additional allowed violation spends at most four units of
the distance budget and costs a factor six, integrating the tails gives
a homogeneous bound. This remains useful for short protected distances,
including distances fixed while the number of data sites grows.
-/

open Matrix Finset Real

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : κ → Pauli ι} {L r : ℕ} {C : ℝ}

private theorem log_six : log 6 + 4 / 160 ≤ 11 / 6 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9, log_three_lt_d9]

private theorem cost (hC : 160 ≤ C) (a : ℕ) :
    log 6 * (a : ℝ) + (L : ℝ) / C ≤ 11 / 6 * a + (↑(L - 4 * a) : ℝ) / C := by
  have hp : 0 < C := by linarith
  have hl : (L : ℝ) ≤ ↑(L - 4 * a) + 4 * (a : ℝ) := by
    exact_mod_cast (show L ≤ L - 4 * a + 4 * a by omega)
  have hd := div_le_div_of_nonneg_right hl hp.le
  rw [add_div] at hd
  have hd' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (a : ℝ))
    (by norm_num : (0 : ℝ) < 160) hC
  linarith only [hd, hd', mul_le_mul_of_nonneg_right log_six (Nat.cast_nonneg (α := ℝ) a)]

/-- **A linear bound with no additive correction for exact input.**
A coherent input prefactor `2^(3r)` costs at most `r` in the mean. -/
theorem energy_of_band_tails (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2)
    (hC : 160 ≤ C)
    (ht : ∀ a ℓ : ℕ, 4 * a + ℓ ≤ L →
      exp ((ℓ : ℝ) / C) * syndromeBallMass G φ z a ≤ 6 ^ a * 2 ^ (3 * r) * ‖φ‖ ^ 2) :
    (L : ℝ) * ‖φ‖ ^ 2 ≤ 11 / 5 * C * (checkEnergy G φ z + r * ‖φ‖ ^ 2) := by
  let x := (L : ℝ) / C - log 2 * (3 * r)
  have hm := sum_syndromeMass hH hc φ
  have hh := mean_ge_of_exponential_tails (w := hammingDist z) (x := x)
    (syndromeMass_nonneg G φ) (by norm_num : (0 : ℝ) < 11 / 6)
  rw [hm] at hh
  have he : x * (1 - exp (-(11 / 6))) * ‖φ‖ ^ 2 ≤ 11 / 6 * checkEnergy G φ z := by
    apply hh
    intro a
    have h : exp ((↑(L - 4 * a) : ℝ) / C) * syndromeBallMass G φ z a ≤
        6 ^ a * 2 ^ (3 * r) * ‖φ‖ ^ 2 := by
      by_cases ha : 4 * a ≤ L
      · exact ht a _ (by omega)
      rw [Nat.sub_eq_zero_of_le (by omega : L ≤ 4 * a), Nat.cast_zero, zero_div, exp_zero,
        one_mul]
      refine le_trans (b := ‖φ‖ ^ 2) ?_ (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))))
      rw [← hm]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun y _ _ => syndromeMass_nonneg _ _ _)
    refine le_of_mul_le_mul_left (h.trans ?_) (exp_pos _)
    rw [← mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show (6 : ℝ) ^ a = exp ((a : ℝ) * log 6) by
      rw [exp_natCast_mul, exp_log (by norm_num)],
      show (2 : ℝ) ^ (3 * r) = exp ((↑(3 * r) : ℝ) * log 2) by
        rw [exp_natCast_mul, exp_log (by norm_num)], ← exp_add, exp_le_exp]
    unfold x
    push_cast
    linarith only [cost (L := L) hC a]
  have hb : x * ‖φ‖ ^ 2 ≤ 11 / 5 * checkEnergy G φ z := by
    by_cases hx : x ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _)).trans
        (mul_nonneg (by norm_num) (checkEnergy_nonneg _ _ _))
    have h₆ : exp (-(11 / 6)) ≤ 1 / 6 := by
      rw [exp_neg, one_div]
      exact (inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).1
        (show log 6 ≤ 11 / 6 by linarith only [log_six])))
    linarith only [he, mul_le_mul_of_nonneg_left h₆
      (mul_nonneg (not_le.mp hx).le (sq_nonneg ‖φ‖))]
  have hh' := mul_le_mul_of_nonneg_right log_two_lt_d9.le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg ‖φ‖))
  have hC' : 0 < C := by linarith
  rw [mul_comm (11 / 5 : ℝ) C, mul_assoc, ← div_le_iff₀' hC', mul_div_right_comm]
  unfold x at hb
  linarith only [hb, hh', mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg ‖φ‖)]

end Pauli
