/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# From weighted collision estimates to small-ball bounds

Consider a nonnegative kernel `exp (-d y z)`. A bound for the quadratic
form with arbitrary nonnegative test functions controls every set of
small diameter without paying for its cardinality. It also bounds the
Laplace transform of any function dominating pair distances by the sum
of the two values. No triangle inequality or independence among the
coordinates of an outcome is required.
-/

namespace Finset

open Real

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {d : Ω → Ω → ℝ} {K : ℝ} {m : ℕ}

/-- The kernel `exp (-d)` on `L²(μ)` has Rayleigh quotients at most
`K^(-1/m)` on nonnegative functions (for positive `K` and `m`). -/
def CollisionBound (μ : Ω → ℝ) (d : Ω → Ω → ℝ) (K : ℝ) (m : ℕ) : Prop :=
  ∀ f : Ω → ℝ, (∀ y, 0 ≤ f y) →
    K * (∑ y, (f y * μ y) * ∑ z, (f z * μ z) * exp (-d y z)) ^ m ≤
      (∑ y, f y ^ 2 * μ y) ^ m

namespace CollisionBound

/-- Dominate a rank-one kernel to obtain a one-copy bound.
Only the rank-one vector itself needs to be tested. -/
theorem mul_square_pow_le (h : CollisionBound μ d K m) (hμ : ∀ y, 0 ≤ μ y)
    (hK : 0 ≤ K) (hm : m ≠ 0) {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hle : ∀ y z, f y * f z ≤ exp (-d y z)) :
    K * (∑ y, f y ^ 2 * μ y) ^ m ≤ 1 := by
  let M := ∑ y, f y ^ 2 * μ y
  have hM : 0 ≤ M := sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
  rcases hM.eq_or_lt with he | hp
  · change K * M ^ m ≤ _
    rw [← he, zero_pow hm, mul_zero]
    exact zero_le_one
  have hsq : M * M ≤ ∑ y, (f y * μ y) * ∑ z, (f z * μ z) * exp (-d y z) := by
    unfold M
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun z _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hle y z) (mul_nonneg (hf z) (hμ z)))
      (mul_nonneg (hf y) (hμ y)))
    exact le_of_eq (by ring)
  apply (mul_le_mul_iff_left₀ (pow_pos hp m)).mp
  rw [one_mul, mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM hM) hsq _)
    hK).trans (h f hf)

/-- Laplace transform of a cost measured from a single center. -/
theorem mul_laplace_pow_le (h : CollisionBound μ d K m) (hμ : ∀ y, 0 ≤ μ y)
    (hK : 0 ≤ K) (hm : m ≠ 0) (g : Ω → ℝ) (hg : ∀ y z, d y z ≤ g y + g z) :
    K * (∑ y, μ y * exp (-(2 * g y))) ^ m ≤ 1 := by
  have ht := h.mul_square_pow_le hμ hK hm (fun y => (exp_pos (-g y)).le)
    (fun y z => by rw [← exp_add, ← neg_add, exp_le_exp]; exact neg_le_neg (hg y z))
  simp_rw [sq, ← exp_add, ← neg_add, ← two_mul, mul_comm (exp _)] at ht
  exact ht

/-- A set of diameter `R` has exponentially small mass when
`m * R` is below `log K`. The exponent on the mass is `m`. -/
theorem mul_mass_le (h : CollisionBound μ d K m) (hμ : ∀ y, 0 ≤ μ y)
    (hK : 0 < K) (hm : m ≠ 0) (T : Finset Ω) {R r : ℝ}
    (hT : ∀ y ∈ T, ∀ z ∈ T, d y z ≤ R) (hr : m * (r + R) ≤ log K) :
    exp r * (∑ y ∈ T, μ y) ≤ 1 := by
  classical
  let f (y) := if y ∈ T then exp (-(R / 2)) else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> positivity
  have hle (y z) : f y * f z ≤ exp (-d y z) := by
    unfold f
    split_ifs with hy hz
    · rw [← exp_add, exp_le_exp]
      linarith [hT y hy z hz]
    · rw [mul_zero]; exact (exp_pos _).le
    · rw [zero_mul]; exact (exp_pos _).le
    · rw [zero_mul]; exact (exp_pos _).le
  have ht := h.mul_square_pow_le hμ hK.le hm hf hle
  have he : ∑ y, f y ^ 2 * μ y = exp (-R) * (∑ y ∈ T, μ y) := by
    rw [← sum_filter_of_ne (s := univ) (p := fun y => y ∈ T)
      (fun y _ hne => by by_contra hn; simp [f, hn] at hne),
      filter_mem_eq_inter, univ_inter, Finset.mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [show f y = exp (-(R / 2)) from ite_eq_left hy, sq, ← exp_add,
      show -(R / 2) + -(R / 2) = -R by ring]
  rw [he] at ht
  refine le_of_pow_le_pow_left₀ hm zero_le_one ?_
  rw [one_pow]
  have hk : exp (r + R) ^ m ≤ K := by
    rw [← exp_natCast_mul, ← exp_log hK, exp_le_exp]
    exact hr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hk
    (pow_nonneg (mul_nonneg (exp_pos (-R)).le (sum_nonneg fun y _ => hμ y)) m)).trans ht)
  rw [← mul_pow, ← mul_assoc, ← exp_add, add_neg_cancel_right]

/-- The average pair distance controls the same exponent. This version
retains the distribution of the two outcomes, without a choice of center. -/
theorem log_le_mean (h : CollisionBound μ d K m) (hμ : ∀ y, 0 ≤ μ y)
    (hK : 0 < K) (h1 : ∑ y, μ y = 1) :
    log K ≤ m * (∑ y, μ y * ∑ z, μ z * d y z) := by
  have hj (g : Ω → ℝ) : exp (-(∑ y, μ y * g y)) ≤ ∑ y, μ y * exp (-g y) := by
    simpa only [smul_eq_mul, mul_neg, sum_neg_distrib] using
      convexOn_exp.map_sum_le (fun y _ => hμ y) h1 (fun y _ => Set.mem_univ (-g y))
  have he := (hj (fun y => ∑ z, μ z * d y z)).trans
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hj (d y)) (hμ y))
  have hh := h (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_pow, one_mul, h1] at hh
  have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he m) hK.le).trans hh
  rw [← exp_natCast_mul, ← exp_log hK, ← exp_add, exp_le_one_iff, mul_neg] at ht
  exact sub_nonpos.mp ht

end CollisionBound
end Finset
