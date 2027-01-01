/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.SignedCube

/-!
# Bounding a family of tests by near-antipodal overlaps

The test at x has score P x against a fixed vector v and squared
norm at most M times that score. To bound the average, it suffices
to bound the overlaps of tests at pairs that agree on at most t
coordinates. Keeping the pair bound proportional to the sum of
their scores avoids taking a square root of the spectral error.
-/

open Finset Bonami

namespace SignedCube

variable {n t : ℕ} {ι : Type*} [Fintype ι]

private theorem quadratic_sum (ht : t ≤ n) (u : (Fin n → Bool) → ι → ℝ) :
    ∑ i, (∑ x, u x i) ^ 2 ≤ 2 ^ n *
      (error n t * (∑ x, ∑ i, u x i ^ 2) +
        ∑ z, coeff n t z * ∑ x, ∑ i, u x i * u (opposite x z) i) := by
  refine (sum_le_sum (s := univ) fun i _ => quadratic ht (fun x => u x i)).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib]
  congr 1
  rw [sum_comm (f := fun i x => u x i * u x i), sum_comm
    (f := fun i z => coeff n t z * ∑ x, u x i * u (opposite x z) i)]
  simp only [sq, ← mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm (f := fun i x => u x i * u (opposite x z) i)]

private theorem mixed_le (P : (Fin n → Bool) → ℝ) (u : (Fin n → Bool) → ι → ℝ) {B : ℝ}
    (hpair : ∀ x z, wt z ≤ t →
      |∑ i, u x i * u (opposite x z) i| ≤ B * ((P x + P (opposite x z)) / 2)) :
    ∑ z, coeff n t z * ∑ x, ∑ i, u x i * u (opposite x z) i ≤
      (∑ z, |coeff n t z|) * (B * ∑ x, P x) := by
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : wt z ≤ t
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    refine (sum_le_sum fun x _ => hpair x z hz).trans_eq ?_
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_opposite, add_self_div_two]
  rw [coeff_zero (lt_of_not_ge hz), abs_zero, zero_mul, zero_mul]

/-- A test family with overlaps at most B times the mean of the two scores
for pairs agreeing in at most t coordinates. For a perfect test the score
is M², so the normalized average is at most error + (B/M) ∑ |coeff|. -/
theorem score_sum_le (ht : t ≤ n) {P : (Fin n → Bool) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (v : ι → ℝ) (u : (Fin n → Bool) → ι → ℝ)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hv : ∑ i, v i ^ 2 ≤ M)
    (hs : ∀ x, ∑ i, v i * u x i = P x)
    (hu : ∀ x, ∑ i, u x i ^ 2 ≤ M * P x)
    (hpair : ∀ x z, wt z ≤ t →
      |∑ i, u x i * u (opposite x z) i| ≤ B * ((P x + P (opposite x z)) / 2)) :
    ∑ x, P x ≤ 2 ^ n * M * (M * error n t + B * ∑ z, |coeff n t z|) := by
  have he : 0 ≤ error n t := (Real.exp_pos _).le
  have hp := sum_nonneg (s := univ) fun x _ => hP x
  rcases hp.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hp
  have hc := sum_mul_sq_le_sq_mul_sq univ v (fun i => ∑ x, u x i)
  simp only [mul_sum, sum_comm (f := fun i x => v i * u x i), hs] at hc
  rw [← mul_sum] at hc
  rw [← sq]
  refine hc.trans ((mul_le_mul hv (quadratic_sum ht u)
    (sum_nonneg fun i _ => sq_nonneg _) hM).trans ?_)
  have hd := sum_le_sum (s := univ) fun x _ => hu x
  rw [← mul_sum] at hd
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hd he) (mixed_le P u hpair))
    (by positivity)) hM).trans_eq ?_
  ring

end SignedCube
