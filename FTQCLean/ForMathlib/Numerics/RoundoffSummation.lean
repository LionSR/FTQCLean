/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rounding error analysis of recursive summation

In the standard model of floating-point arithmetic, every operation is exact up to a relative
error of at most the unit roundoff `u`: `fl(a + b) = (a + b)(1 + δ)` with `|δ| ≤ u`.  Recursive
summation computes `ŝ₁ = x₀` and `ŝ_{k+1} = fl(ŝ_k + x_k) = (ŝ_k + x_k)(1 + δ_k)`.

**Theorem** (`error_le`, Wilkinson; Higham, *Accuracy and Stability of Numerical Algorithms*,
§4.2).  After `n ≥ 1` terms,

`|ŝ_n - ∑_{i<n} x_i| ≤ ((1 + u)^{n-1} - 1) ∑_{i<n} |x_i|`.

**Lemma** (`one_add_pow_sub_one_le`, Higham Lemma 3.1).  If `n u < 1` then
`(1 + u)^n - 1 ≤ γ_n := n u / (1 - n u)`.  So the error is at most `γ_{n-1} ∑ |x_i|`.

The same analysis covers inner products (`dot_error_le`).  The products are rounded first,
`p_i = x_i y_i (1 + ε_i)`, and the error is at most `((1 + u)^n - 1) ∑ |x_i y_i|`.
-/

open Finset Real

namespace RoundoffSummation

/-- **Higham's `γ_n` bound**: `(1+u)^n - 1 ≤ n u / (1 - n u)` when `0 ≤ u` and `n u < 1`. -/
theorem one_add_pow_sub_one_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hnu : n * u < 1) :
    (1 + u) ^ n - 1 ≤ n * u / (1 - n * u) := by
  have h1 : (1 + u) ^ n ≤ exp (n * u) := by
    rw [show exp (n * u) = exp u ^ n by rw [← exp_natCast_mul]]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp u]) n
  have h2 : exp (n * u) * (1 - n * u) ≤ 1 := by
    have := add_one_le_exp (-(n * u))
    calc exp (n * u) * (1 - n * u) ≤ exp (n * u) * exp (-(n * u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hpos : 0 < 1 - n * u := by linarith
  rw [le_div_iff₀ hpos]
  have : (1 + u) ^ n * (1 - n * u) ≤ 1 := (mul_le_mul_of_nonneg_right h1 hpos.le).trans h2
  nlinarith

/-- **Error bound for recursive summation.** -/
theorem error_le {u : ℝ} (hu : 0 ≤ u) (x δ s : ℕ → ℝ) (hδ : ∀ k, |δ k| ≤ u) (hs1 : s 1 = x 0)
    (hs : ∀ k, 1 ≤ k → s (k + 1) = (s k + x k) * (1 + δ k)) (n : ℕ) (hn : 1 ≤ n) :
    |s n - ∑ i ∈ range n, x i| ≤ ((1 + u) ^ (n - 1) - 1) * ∑ i ∈ range n, |x i| := by
  induction n, hn using Nat.le_induction with
  | base => simp [hs1]
  | succ k hk ih =>
    have hA : 0 ≤ ∑ i ∈ range k, |x i| := sum_nonneg fun i _ => abs_nonneg _
    have hpow : 1 ≤ (1 + u) ^ (k - 1) := one_le_pow₀ (by linarith)
    set e := s k - ∑ i ∈ range k, x i
    have hdecomp : s (k + 1) - ∑ i ∈ range (k + 1), x i =
        e * (1 + δ k) + δ k * (∑ i ∈ range (k + 1), x i) := by
      rw [hs k hk, sum_range_succ]; simp only [e]; ring
    have hS : |∑ i ∈ range (k + 1), x i| ≤ ∑ i ∈ range (k + 1), |x i| := abs_sum_le_sum_abs _ _
    have h1δ : |1 + δ k| ≤ 1 + u := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (hδ k)]
    rw [hdecomp]
    calc |e * (1 + δ k) + δ k * ∑ i ∈ range (k + 1), x i|
        ≤ |e| * (1 + u) + u * ∑ i ∈ range (k + 1), |x i| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1δ (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul (hδ k) hS (abs_nonneg _) hu
      _ ≤ ((1 + u) ^ (k - 1) - 1) * (∑ i ∈ range k, |x i|) * (1 + u) +
            u * ∑ i ∈ range (k + 1), |x i| := by
          gcongr
      _ ≤ ((1 + u) ^ (k - 1) - 1) * (∑ i ∈ range (k + 1), |x i|) * (1 + u) +
            u * ∑ i ∈ range (k + 1), |x i| := by
          have hsub : ∑ i ∈ range k, |x i| ≤ ∑ i ∈ range (k + 1), |x i| := by
            rw [sum_range_succ]; linarith [abs_nonneg (x k)]
          exact add_le_add_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub (by linarith)) (by linarith)) _
      _ = ((1 + u) ^ (k + 1 - 1) - 1) * ∑ i ∈ range (k + 1), |x i| := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

/-- **The `γ` form**: if `(n - 1) u < 1`, the error is at most `γ_{n-1} ∑ |x_i|`. -/
theorem error_le_gamma {u : ℝ} (hu : 0 ≤ u) (x δ s : ℕ → ℝ) (hδ : ∀ k, |δ k| ≤ u)
    (hs1 : s 1 = x 0) (hs : ∀ k, 1 ≤ k → s (k + 1) = (s k + x k) * (1 + δ k)) (n : ℕ)
    (hn : 1 ≤ n) (hnu : ((n - 1 : ℕ) : ℝ) * u < 1) :
    |s n - ∑ i ∈ range n, x i| ≤
      ((n - 1 : ℕ) * u / (1 - (n - 1 : ℕ) * u)) * ∑ i ∈ range n, |x i| :=
  (error_le hu x δ s hδ hs1 hs n hn).trans
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le hu (n - 1) hnu)
      (sum_nonneg fun _ _ => abs_nonneg _))

/-- **Inner products.**  If the products are computed as `p_i = x_i y_i (1 + ε_i)` and summed
recursively, the error is at most `((1+u)^n - 1) ∑ |x_i y_i|`. -/
theorem dot_error_le {u : ℝ} (hu : 0 ≤ u) (x y ε δ s : ℕ → ℝ) (hε : ∀ k, |ε k| ≤ u)
    (hδ : ∀ k, |δ k| ≤ u) (hs1 : s 1 = x 0 * y 0 * (1 + ε 0))
    (hs : ∀ k, 1 ≤ k → s (k + 1) = (s k + x k * y k * (1 + ε k)) * (1 + δ k)) (n : ℕ)
    (hn : 1 ≤ n) :
    |s n - ∑ i ∈ range n, x i * y i| ≤ ((1 + u) ^ n - 1) * ∑ i ∈ range n, |x i * y i| := by
  set p : ℕ → ℝ := fun i => x i * y i * (1 + ε i)
  have h1 := error_le hu p δ s hδ hs1 hs n hn
  have hp : ∀ i, |p i - x i * y i| ≤ u * |x i * y i| := fun i => by
    simp only [p]
    rw [show x i * y i * (1 + ε i) - x i * y i = x i * y i * ε i by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hε i) (abs_nonneg _)
  have hpabs : ∀ i, |p i| ≤ (1 + u) * |x i * y i| := fun i => by
    have := abs_sub_abs_le_abs_sub (p i) (x i * y i)
    linarith [hp i]
  set A := ∑ i ∈ range n, |x i * y i|
  have hA : 0 ≤ A := sum_nonneg fun i _ => abs_nonneg _
  have hP : ∑ i ∈ range n, |p i| ≤ (1 + u) * A := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hpabs i
  have hdiff : |∑ i ∈ range n, p i - ∑ i ∈ range n, x i * y i| ≤ u * A := by
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hp i)
  have hpow : 1 ≤ (1 + u) ^ (n - 1) := one_le_pow₀ (by linarith)
  have key : ((1 + u) ^ (n - 1) - 1) * ((1 + u) * A) + u * A = ((1 + u) ^ n - 1) * A := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  calc |s n - ∑ i ∈ range n, x i * y i|
      ≤ |s n - ∑ i ∈ range n, p i| + |∑ i ∈ range n, p i - ∑ i ∈ range n, x i * y i| :=
        abs_sub_le _ _ _
    _ ≤ ((1 + u) ^ (n - 1) - 1) * ((1 + u) * A) + u * A :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hP (by linarith))) hdiff
    _ = ((1 + u) ^ n - 1) * A := key

end RoundoffSummation
