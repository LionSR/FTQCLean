/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Overlap

/-!
# The single-row exponent and a necessary size of the lookahead

The central binomial coefficient is at least the average one.
Consequently the upper and lower estimates on the overlap differ
by at most a linear factor in w at constant positive p. The base
is 2 sqrt(p (1-p)), the binary symmetric channel coefficient.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ}

theorem middle (w : ℕ) : (2 : ℝ) ^ w ≤ (w + 1 : ℝ) * w.choose (w / 2) := by
  have e : 2 ^ w ≤ (w + 1) * w.choose (w / 2) := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum (s := range (w + 1)) (fun i _ => Nat.choose_le_middle i w)).trans_eq
      (by rw [sum_const, card_range, smul_eq_mul])
  exact_mod_cast e

noncomputable def coefficient (p : ℝ) := 2 * root p

theorem limits (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (w : ℕ) :
    p * coefficient p ^ w ≤ (w + 1 : ℝ) * overlap p w ∧
      overlap p w ≤ coefficient p ^ w := by
  have u : p ≤ 1 := by linarith
  have pos (R : Finset (Fin w)) : 0 ≤ weight p R :=
    faultWeight_nonneg (fun _ => hp) (fun _ => u) R
  have rn : 0 ≤ root p := Real.sqrt_nonneg _
  rw [coefficient, mul_pow, overlap_sum]
  constructor
  · let B := powersetCard (w / 2) (univ : Finset (Fin w))
    have b : B.card = w.choose (w / 2) := by simp [B]
    calc
      _ ≤ p * (((w + 1 : ℝ) * w.choose (w / 2)) * root p ^ w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (middle w) (pow_nonneg rn w)) hp
      _ = (w + 1 : ℝ) * ∑ _ ∈ B, p * root p ^ w := by
        rw [sum_const, b, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun R h => balanced hp hu R (mem_powersetCard.mp h).2).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun R _ _ => le_min (pos _) (pos _))
  refine (sum_le_sum fun R _ => geometric hp u R).trans_eq ?_
  simp [nsmul_eq_mul, Fintype.card_finset]

theorem coefficient_range (hp : 0 < p) (hu : p < 1 / 2) :
    0 < coefficient p ∧ coefficient p < 1 := by
  have h : 0 < root p := Real.sqrt_pos.mpr (mul_pos hp (by linarith))
  have e := square_root hp.le (show p ≤ 1 by linarith)
  unfold coefficient
  constructor
  · positivity
  nlinarith only [h, e, sq_pos_of_pos (show 0 < 1 / 2 - p by linarith)]

end SurfaceComputation.ToggleLaw
