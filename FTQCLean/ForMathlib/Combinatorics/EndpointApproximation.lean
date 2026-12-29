/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating one endpoint of an integer interval

The least-squares projection of the indicator of zero on 0,…,n
onto the polynomials of degree below t has squared error
∏_{j=0}^{t−1} (n+1−t+j)/(n+1+j). A single finite difference of
a product of linear factors gives the projection. Summation by
parts verifies the reproducing property without requiring a basis
of orthogonal polynomials.

We use the equivalent degree test by vanishing differences. This
gives explicit constants for the upper bound on approximate degree
of NOR used in Kondra et al., arXiv:2608.01308, Theorem S2 and
Lemma S3, following de Wolf, Quantum Inf. Comput. 8 (2008).
-/

open Finset Real

namespace EndpointApproximation

/-- Forward difference with the sign chosen to preserve the left
endpoint in summation by parts. -/
def step (f : ℕ → ℝ) (k : ℕ) : ℝ := f k - f (k + 1)

variable {n t : ℕ} {f q : ℕ → ℝ}

theorem diff_succ (f : ℕ → ℝ) (t k : ℕ) :
    step^[t + 1] f k = step^[t] f k - step^[t] f (k + 1) := by
  rw [Function.iterate_succ_apply']
  rfl

theorem diff_shift (f : ℕ → ℝ) (t k : ℕ) :
    step^[t] (fun i => f (i + 1)) k = step^[t] f (k + 1) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [diff_succ, diff_succ, ih, ih]

private theorem diff_div (f : ℕ → ℝ) (b : ℝ) (t k : ℕ) :
    step^[t] (fun i => f i / b) k = step^[t] f k / b := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [diff_succ, diff_succ, ih, ih, sub_div]

/-- Leibniz rule when one factor is affine. -/
theorem diff_mul_linear (a : ℝ) (f : ℕ → ℝ) (t k : ℕ) :
    step^[t + 1] (fun i => (a - i) * f i) k =
      (a - k) * step^[t + 1] f k + (t + 1 : ℝ) * step^[t] f (k + 1) := by
  induction t generalizing k with
  | zero =>
    rw [diff_succ, diff_succ]
    simp only [Function.iterate_zero_apply, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  | succ t ih =>
    rw [diff_succ, ih, ih, diff_succ f (t + 1), diff_succ f t (k + 1)]
    push_cast
    ring

private theorem diff_prod (a : ℕ → ℝ) (m : ℕ) (hf : step^[t] f = 0) :
    step^[m + t] (fun k => (∏ i ∈ range m, (a i - k)) * f k) = 0 := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    let g := fun k : ℕ => (∏ i ∈ range m, (a i - k)) * f k
    change step^[m + t] g = 0 at ih
    have he : (fun k : ℕ => (∏ i ∈ range (m + 1), (a i - k)) * f k) =
        fun k => (a m - k) * g k := by
      ext k
      rw [prod_range_succ, mul_comm _ (a m - k), mul_assoc]
    rw [he, Nat.succ_add]
    ext k
    rw [diff_mul_linear, diff_succ, ih]
    simp

private theorem diff_vanish {k : ℕ} (h : ∀ i, k ≤ i → i ≤ k + t → f i = 0) :
    step^[t] f k = 0 := by
  induction t generalizing k with
  | zero => exact h k le_rfl le_rfl
  | succ t ih =>
    rw [diff_succ, ih (fun i hi hj => h i hi (by omega)),
      ih (fun i hi hj => h i (by omega) (by omega)), sub_zero]

private theorem single (h : ∀ i, 0 < i → i ≤ t → f i = 0) : step^[t] f 0 = f 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [diff_succ, ih (fun i hi hj => h i hi (by omega)),
      diff_vanish (fun i hi hj => h i (by omega) (by omega)), sub_zero]

private theorem two_ends {k : ℕ} (ht : 0 < t)
    (h : ∀ i, k < i → i < k + t → f i = 0) :
    step^[t] f k = f k + (-1 : ℝ) ^ t * f (k + t) := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    rcases t.eq_zero_or_pos with rfl | ht'
    · rw [diff_succ]
      simp [sub_eq_add_neg]
    rw [diff_succ, ih ht' (fun i hi hj => h i hi (by omega)),
      ih ht' (fun i hi hj => h i (by omega) (by omega)), h (k + t) (by omega) (by omega),
      h (k + 1) (by omega) (by omega), show k + 1 + t = k + (t + 1) by omega, pow_succ]
    ring

private theorem by_parts (f q : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, step f (k + 1) * q (k + 1) =
      f 1 * q 0 - f (n + 1) * q n - ∑ k ∈ range n, f (k + 1) * step q k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := fun k => f (k + 1) * step q k), ih]
    unfold step
    ring

private theorem reproduce (hl : ∀ i, 0 < i → i < t → f i = 0)
    (hr : ∀ i, n < i → i ≤ n + t → f i = 0) (hq : step^[t] q = 0) :
    ∑ k ∈ range (n + 1), step^[t] f k * q k = f 0 * q 0 := by
  induction t generalizing n f q with
  | zero =>
    change q = 0 at hq
    simp [hq]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hq
    rw [sum_range_succ', Function.iterate_succ_apply', by_parts, step,
      single (fun i hi hj => hl i hi (by omega)),
      diff_vanish (k := n + 1) (fun i hi hj => hr i (by omega) (by omega))]
    suffices ∑ k ∈ range n, step^[t] f (k + 1) * step q k = 0 by
      rw [this]
      ring
    rcases t.eq_zero_or_pos with rfl | ht
    · change step q = 0 at hq
      simp [hq]
    obtain _ | m := n
    · simp
    have h₁ : f 1 = 0 := hl 1 (by omega) (by omega)
    have hi := ih (n := m) (f := fun i => f (i + 1))
      (fun i hi hj => hl _ (by omega) (by omega))
      (fun i hi hj => hr _ (by omega) (by omega)) hq
    simp_rw [diff_shift] at hi
    rw [hi, h₁, zero_mul]

/-- The seed of the endpoint projection, vanishing at two strings of grid points. -/
noncomputable def product (n t k : ℕ) : ℝ :=
  (∏ i ∈ range t, ((i : ℝ) + 1 - k)) * ∏ i ∈ range (t + 1), ((n : ℝ) + i + 1 - k)

theorem product_pos (n t : ℕ) : 0 < product n t 0 := by
  simp only [product, Nat.cast_zero, sub_zero]
  exact mul_pos (prod_pos fun i _ => by positivity) (prod_pos fun i _ => by positivity)

private theorem product_left (n t i : ℕ) (h : 0 < i) (hi : i < t + 1) :
    product n t i = 0 := by
  unfold product
  refine mul_eq_zero_of_left (prod_eq_zero (mem_range.2 (show i - 1 < t by omega)) ?_) _
  rw [Nat.cast_sub h, Nat.cast_one]
  ring

private theorem product_right (n t i : ℕ) (h : n < i) (hi : i ≤ n + (t + 1)) :
    product n t i = 0 := by
  unfold product
  refine mul_eq_zero_of_right _ (prod_eq_zero
    (mem_range.2 (show i - n - 1 < t + 1 by omega)) ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ i - n), Nat.cast_sub h.le, Nat.cast_one]
  ring

private theorem product_deg (n t : ℕ) : step^[t + 1 + (t + 1)] (product n t) = 0 := by
  have hz : step^[1] (fun _ => 1) = 0 := by ext k; simp [step]
  have h := diff_prod (fun i => (i : ℝ) + 1) t
    (diff_prod (fun i => (n : ℝ) + i + 1) (t + 1) hz)
  simp only [mul_one] at h
  rw [show t + 1 + (t + 1) = t + (t + 1 + 1) by omega]
  exact h

/-- The least-squares approximation to a point mass by a polynomial
of degree at most t, sampled at nonnegative integers. -/
noncomputable def kernel (n t k : ℕ) : ℝ :=
  step^[t + 1] (product n t) k / product n t 0

theorem kernel_deg (n t : ℕ) : step^[t + 1] (kernel n t) = 0 := by
  ext k
  unfold kernel
  rw [diff_div, ← Function.iterate_add_apply, product_deg]
  simp

/-- Exact reproduction of the value at zero for all degree-t tests. -/
theorem kernel_reproduce (n : ℕ) (hq : step^[t + 1] q = 0) :
    ∑ k ∈ range (n + 1), kernel n t k * q k = q 0 := by
  simp_rw [kernel, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, reproduce (product_left n t) (product_right n t) hq,
    mul_div_cancel_left₀ _ (product_pos n t).ne']

private theorem reflect (t : ℕ) :
    ∏ i ∈ range t, ((i : ℝ) + 1 - (t + 1 : ℕ)) =
      (-1 : ℝ) ^ t * ∏ i ∈ range t, ((i : ℝ) + 1) := by
  rw [← prod_range_reflect (fun i => (i : ℝ) + 1) t,
    show (-1 : ℝ) ^ t = ∏ _i ∈ range t, (-1 : ℝ) by rw [prod_const, card_range],
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [Nat.cast_sub (by omega : i ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t)]
  push_cast
  ring

private theorem kernel_zero (n t : ℕ) :
    kernel n t 0 = 1 - ∏ i ∈ range (t + 1), ((n : ℝ) + i - t) / (n + i + (1 : ℝ)) := by
  have h := two_ends (k := 0) (f := product n t) (Nat.succ_pos t)
    (by simpa only [zero_add] using product_left n t)
  rw [Nat.zero_add] at h
  rw [kernel, h, add_div, div_self (product_pos n t).ne', sub_eq_add_neg, add_right_inj,
    prod_div_distrib]
  have hp : (∏ i ∈ range t, ((i : ℝ) + 1)) ≠ 0 :=
    (prod_pos fun i _ => by positivity).ne'
  have he : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t = -1 := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  unfold product
  rw [reflect]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_succ, add_sub_add_right_eq_sub]
  rw [← mul_assoc, ← mul_assoc, he, neg_one_mul, neg_mul, neg_div, mul_div_mul_left _ _ hp]

/-- Squared projection error with counting measure on the integer grid. -/
theorem error_eq (n t : ℕ) :
    ∑ k ∈ range (n + 1), (kernel n t k - if k = 0 then 1 else 0) ^ 2 =
      ∏ i ∈ range (t + 1), ((n : ℝ) + i - t) / (n + i + (1 : ℝ)) := by
  have he := kernel_reproduce n (kernel_deg n t)
  simp_rw [sub_sq, sq, sum_add_distrib, sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range,
    Nat.succ_pos, ↓reduceIte]
  linarith only [he, kernel_zero n t]

/-- A uniform error bound from the exact grid norm. -/
theorem error_le (ht : t ≤ n) :
    ∑ k ∈ range (n + 1), (kernel n t k - if k = 0 then 1 else 0) ^ 2 ≤
      exp (-((t + 1 : ℝ) ^ 2) / (n + t + 1)) := by
  rw [error_eq]
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  let a := -((t : ℝ) + 1) / (n + t + 1)
  calc
    _ ≤ ∏ _i ∈ range (t + 1), exp a := by
      refine prod_le_prod₀ (fun i _ => div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by positivity)) fun i hi => ?_
      have hi' : (i : ℝ) ≤ t := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hi)
      refine le_trans ?_ (add_one_le_exp a)
      rw [show ((n : ℝ) + i - t) / (n + i + 1) = 1 - (t + 1) / (n + i + 1) by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff (by positivity)]; ring]
      unfold a
      rw [neg_div, neg_add_eq_sub]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith)) _
    _ = _ := by
      rw [prod_const, card_range, ← exp_natCast_mul]
      congr 1
      unfold a
      push_cast
      ring

theorem abs_error_le (ht : t ≤ n) {k : ℕ} (hk : k ≤ n) :
    |kernel n t k - if k = 0 then 1 else 0| ≤
      exp (-((t + 1 : ℝ) ^ 2) / (2 * (n + t + 1))) := by
  have hs := single_le_sum (f := fun k => (kernel n t k - if k = 0 then 1 else 0) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hk))
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs, sq (exp _), ← exp_add, show ∀ a b : ℝ, a / (2 * b) + a / (2 * b) = a / b by
    intro a b; rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]]
  exact hs.trans (error_le ht)

theorem abs_kernel_le (t : ℕ) {k : ℕ} (hk : k ≤ n) : |kernel n t k| ≤ 1 := by
  have hs (j : ℕ) (hj : j ≤ n) : kernel n t j * kernel n t j ≤ kernel n t 0 :=
    le_trans (single_le_sum (f := fun i => kernel n t i * kernel n t i)
      (fun _ _ => mul_self_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hj)))
      (kernel_reproduce n (kernel_deg n t)).le
  have h₀ : kernel n t 0 ≤ 1 := by
    linarith only [hs 0 (Nat.zero_le n), sq_nonneg (kernel n t 0 - 1)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, sq, one_pow]
  exact (hs k hk).trans h₀

end EndpointApproximation
