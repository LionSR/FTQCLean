/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KhintchineMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moment generating functions of squared Rademacher sums

For `S = ∑ᵢ aᵢ εᵢ` with `σ² = ∑ᵢ aᵢ²` (sums over the `2ⁿ` sign patterns):

* `mgf_sq_le` : for `0 ≤ t` and `t σ² ≤ 1/4`, `∑ₓ e^{t S²} ≤ 2ⁿ e^{t σ² + 8 t² σ⁴}`;
* `mgf_neg_sq_le` : for `0 ≤ t`, `∑ₓ e^{-t S²} ≤ 2ⁿ e^{-t σ² + (3/2) t² σ⁴}`.

The first uses the Gaussian domination `𝔼 S^{2m} ≤ (2m-1)!! σ^{2m}` of
`KhintchineMoments` and `(2m-1)!! ≤ 2^m m!`, summed against the exponential series. The second
uses `e^{-y} ≤ 1 - y + y²/2` (`y ≥ 0`) and the sharp fourth moment `𝔼 S⁴ ≤ 3σ⁴`. These are the
two halves of the χ²-type concentration behind the Johnson–Lindenstrauss lemma.
-/

open Finset Real Nat

namespace RademacherMGF

open Khintchine

variable {n : ℕ}

/-- `k!! ≤ (k+1)!!`. -/
theorem dfact_le_succ : ∀ k : ℕ, k‼ ≤ (k + 1)‼
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [doubleFactorial_add_two, show k + 2 + 1 = (k + 1) + 2 by ring, doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) (dfact_le_succ k)

/-- `(2m-1)!! ≤ 2^m m!`. -/
theorem dfact_le (m : ℕ) : (2 * m - 1)‼ ≤ 2 ^ m * m ! := by
  rw [← doubleFactorial_two_mul]
  cases m with
  | zero => simp
  | succ m =>
    have := dfact_le_succ (2 * (m + 1) - 1)
    rwa [show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega] at this

/-- `e^{-y} ≤ 1 - y + y²/2` for `y ≥ 0`. -/
theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hy
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos y)]
  have : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y ^ 2)]
  have h2 : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h h2]

lemma hasSum_exp (y : ℝ) : HasSum (fun m : ℕ => y ^ m / m !) (exp y) := by
  rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y

/-- The exact series bound `∑ₓ e^{t S²} ≤ 2ⁿ ((1 - 2tσ²)⁻¹ - tσ²)`. -/
theorem mgf_sq_le_series (a : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hu : 2 * (t * ∑ i, a i ^ 2) < 1) :
    ∑ x, exp (t * S a x ^ 2) ≤ 2 ^ n * ((1 - 2 * (t * ∑ i, a i ^ 2))⁻¹ - t * ∑ i, a i ^ 2) := by
  set v := t * ∑ i, a i ^ 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg ht (sum_nonneg fun _ _ => sq_nonneg _)
  have hL : HasSum (fun m : ℕ => ∑ x, (t * S a x ^ 2) ^ m / m !) (∑ x, exp (t * S a x ^ 2)) :=
    hasSum_sum fun x _ => hasSum_exp _
  have hR : HasSum (fun m : ℕ => 2 ^ n * ((2 * v) ^ m - if m = 1 then v else 0))
      (2 ^ n * ((1 - 2 * v)⁻¹ - v)) :=
    ((hasSum_geometric_of_lt_one (by positivity) hu).sub (hasSum_ite_eq 1 v)).mul_left _
  refine hasSum_le (fun m => ?_) hL hR
  have hmom := KhintchineMoments.sum_pow_le a m
  have hterm : ∑ x, (t * S a x ^ 2) ^ m / m ! = t ^ m / m ! * ∑ x, S a x ^ (2 * m) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [mul_pow, ← pow_mul]; ring
  rw [hterm]
  have hfac : (0 : ℝ) < m ! := by exact_mod_cast factorial_pos m
  have hb : t ^ m / m ! * ∑ x, S a x ^ (2 * m) ≤
      2 ^ n * ((2 * m - 1)‼ : ℝ) / m ! * v ^ m := by
    calc t ^ m / m ! * ∑ x, S a x ^ (2 * m)
        ≤ t ^ m / m ! * (2 ^ n * ((2 * m - 1)‼ : ℝ) * (∑ i, a i ^ 2) ^ m) := by
          gcongr
      _ = 2 ^ n * ((2 * m - 1)‼ : ℝ) / m ! * v ^ m := by rw [hv, mul_pow]; field_simp
  refine hb.trans ?_
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp
    · simp; linarith
  · have hm1 : m ≠ 1 := by omega
    simp only [hm1, ↓reduceIte, sub_zero]
    have hd : ((2 * m - 1)‼ : ℝ) ≤ 2 ^ m * m ! := by exact_mod_cast dfact_le m
    have : ((2 * m - 1)‼ : ℝ) / m ! ≤ 2 ^ m := by rwa [div_le_iff₀ hfac]
    calc 2 ^ n * ((2 * m - 1)‼ : ℝ) / m ! * v ^ m
        = 2 ^ n * (((2 * m - 1)‼ : ℝ) / m !) * v ^ m := by ring
      _ ≤ 2 ^ n * 2 ^ m * v ^ m := by gcongr
      _ = 2 ^ n * (2 * v) ^ m := by rw [mul_pow, hv, mul_pow]; ring

/-- **Upper MGF bound**: `∑ₓ e^{t S²} ≤ 2ⁿ e^{tσ² + 8t²σ⁴}` for `0 ≤ tσ² ≤ 1/4`. -/
theorem mgf_sq_le (a : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (hu : t * ∑ i, a i ^ 2 ≤ 1 / 4) :
    ∑ x, exp (t * S a x ^ 2) ≤
      2 ^ n * exp (t * ∑ i, a i ^ 2 + 8 * (t * ∑ i, a i ^ 2) ^ 2) := by
  set v := t * ∑ i, a i ^ 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg ht (sum_nonneg fun _ _ => sq_nonneg _)
  refine (mgf_sq_le_series a ht (by linarith)).trans ?_
  gcongr
  have h1 : 0 < 1 - 2 * v := by linarith
  have hinv : (1 - 2 * v)⁻¹ ≤ 1 + 2 * v + 8 * v ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [sq_nonneg v, mul_nonneg hv0 (sq_nonneg v)]
  have := add_one_le_exp (v + 8 * v ^ 2)
  linarith

/-- **Lower MGF bound**: `∑ₓ e^{-t S²} ≤ 2ⁿ e^{-tσ² + (3/2)t²σ⁴}` for `t ≥ 0`. -/
theorem mgf_neg_sq_le (a : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, exp (-(t * S a x ^ 2)) ≤
      2 ^ n * exp (-(t * ∑ i, a i ^ 2) + 3 / 2 * (t * ∑ i, a i ^ 2) ^ 2) := by
  have h1 : ∑ x, exp (-(t * S a x ^ 2)) ≤
      ∑ x, (1 - t * S a x ^ 2 + (t * S a x ^ 2) ^ 2 / 2) :=
    sum_le_sum fun x _ => exp_neg_le (mul_nonneg ht (sq_nonneg _))
  have h2 : ∑ x, (1 - t * S a x ^ 2 + (t * S a x ^ 2) ^ 2 / 2) =
      2 ^ n - t * ∑ x, S a x ^ 2 + t ^ 2 / 2 * ∑ x, S a x ^ 4 := by
    have e : ∀ x, 1 - t * S a x ^ 2 + (t * S a x ^ 2) ^ 2 / 2 =
        1 - t * S a x ^ 2 + t ^ 2 / 2 * S a x ^ 4 := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [h2, sum_sq] at h1
  have h4 := sum_four_le a
  set s := ∑ i, a i ^ 2
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : ∑ x, exp (-(t * S a x ^ 2)) ≤ 2 ^ n * (1 - t * s + 3 / 2 * (t * s) ^ 2) := by
    have : t ^ 2 / 2 * ∑ x, S a x ^ 4 ≤ t ^ 2 / 2 * (3 * 2 ^ n * s ^ 2) := by
      gcongr
    nlinarith
  refine h3.trans ?_
  gcongr
  have := add_one_le_exp (-(t * s) + 3 / 2 * (t * s) ^ 2)
  linarith

end RademacherMGF
