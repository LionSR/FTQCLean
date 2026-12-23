/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The coupon collector

`m` independent uniform draws from `n` coupon types are a uniformly random function
`f : Fin m → Fin n`. Let `X f` be the number of coupon types never drawn.

* `CouponCollector.card_avoid`: exactly `(n - 1) ^ m` functions miss a given coupon.
* `CouponCollector.sum_card_miss`: `∑_f X f = n (n - 1) ^ m` (first moment),
  `CouponCollector.sum_card_miss_sq`: `∑_f X f ^ 2 = n (n - 1) ^ m + n (n - 1) (n - 2) ^ m`
  (second moment).
* `CouponCollector.card_not_surjective_le`: union bound, at most `n (n - 1) ^ m` functions
  miss some coupon.
* `CouponCollector.sq_le_card_not_surjective_mul`: the second-moment lower bound
  `(∑ X)^2 ≤ #{f | f not onto} · ∑ X^2`.
* `CouponCollector.prob_incomplete_le`: if `m ≥ n (log n + c)` then the probability that some
  coupon is still missing after `m` draws is at most `exp (-c)`.
-/

namespace CouponCollector

open Finset

variable {n m : ℕ}

/-- The coupons never drawn by `f`. -/
def miss (f : Fin m → Fin n) : Finset (Fin n) := univ.filter fun c => ∀ i, f i ≠ c

/-- The draw sequences avoiding every coupon of `s`. -/
def avoid (s : Finset (Fin n)) : Finset (Fin m → Fin n) :=
  univ.filter fun f => ∀ i, f i ∉ s

theorem card_avoid_set (s : Finset (Fin n)) : (avoid (m := m) s).card = (n - s.card) ^ m := by
  have : avoid (m := m) s = Fintype.piFinset fun _ => univ \ s := by
    ext f
    simp [avoid, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, Fintype.card_fin]

/-- **Missing one coupon.** -/
theorem card_avoid (c : Fin n) : (avoid (m := m) {c}).card = (n - 1) ^ m := by
  rw [card_avoid_set, card_singleton]

theorem mem_miss {f : Fin m → Fin n} {c : Fin n} : c ∈ miss f ↔ f ∈ avoid {c} := by
  simp [miss, avoid]

theorem mem_miss_and {f : Fin m → Fin n} {c d : Fin n} :
    c ∈ miss f ∧ d ∈ miss f ↔ f ∈ avoid {c, d} := by
  simp [miss, avoid, forall_and]

theorem sum_ite_mem (A : Finset (Fin m → Fin n)) :
    ∑ f : Fin m → Fin n, (if f ∈ A then 1 else 0 : ℕ) = A.card := by simp

/-- **First moment.** -/
theorem sum_card_miss : ∑ f : Fin m → Fin n, (miss f).card = n * (n - 1) ^ m := by
  have key : ∀ f : Fin m → Fin n,
      (miss f).card = ∑ c : Fin n, if f ∈ avoid {c} then 1 else 0 := by
    intro f
    have : miss f = univ.filter fun c => f ∈ avoid {c} := by
      ext c; simp [← mem_miss]
    rw [this, card_filter]
  simp only [key]
  rw [sum_comm]
  simp [card_avoid]

theorem card_cd (c d : Fin n) : ({c, d} : Finset (Fin n)).card = if c = d then 1 else 2 := by
  split_ifs with h
  · simp [h]
  · exact Finset.card_pair h

/-- **Second moment.** -/
theorem sum_card_miss_sq :
    ∑ f : Fin m → Fin n, (miss f).card ^ 2 = n * (n - 1) ^ m + n * (n - 1) * (n - 2) ^ m := by
  have key : ∀ f : Fin m → Fin n,
      (miss f).card ^ 2 = ∑ p : Fin n × Fin n, if f ∈ avoid {p.1, p.2} then 1 else 0 := by
    intro f
    have : miss f ×ˢ miss f = univ.filter fun p : Fin n × Fin n => f ∈ avoid {p.1, p.2} := by
      ext p; simp [← mem_miss_and]
    rw [sq, ← card_product, this, card_filter]
  simp only [key]
  rw [sum_comm]
  simp only [sum_ite_mem, card_avoid_set, card_cd, Fintype.sum_prod_type]
  calc ∑ c : Fin n, ∑ d : Fin n, (n - if c = d then 1 else 2) ^ m
      = ∑ c : Fin n, ((n - 1) ^ m + (n - 1) * (n - 2) ^ m) := by
        refine sum_congr rfl fun c _ => ?_
        rw [← add_sum_erase _ _ (mem_univ c)]
        simp only [↓reduceIte]
        congr 1
        rw [sum_congr rfl fun d hd => (show (n - if c = d then 1 else 2) ^ m = (n - 2) ^ m by
          simp only [(ne_of_mem_erase hd).symm, ↓reduceIte])]
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    _ = n * (n - 1) ^ m + n * (n - 1) * (n - 2) ^ m := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem miss_nonempty_iff {f : Fin m → Fin n} : (miss f).Nonempty ↔ ¬ Function.Surjective f := by
  simp [miss, Function.Surjective, Finset.Nonempty]

/-- The incomplete collections. -/
def incomplete : Finset (Fin m → Fin n) := univ.filter fun f => ¬ Function.Surjective f

/-- **Union bound.** -/
theorem card_not_surjective_le : (incomplete (m := m) (n := n)).card ≤ n * (n - 1) ^ m := by
  rw [← sum_card_miss, incomplete, card_filter]
  refine sum_le_sum fun f _ => ?_
  by_cases h : Function.Surjective f
  · simp [h]
  · simpa [h] using card_pos.2 (miss_nonempty_iff.2 h)

/-- **Second-moment lower bound** (Cauchy–Schwarz). -/
theorem sq_le_card_not_surjective_mul :
    (n * (n - 1) ^ m) ^ 2 ≤
      (incomplete (m := m) (n := n)).card * (n * (n - 1) ^ m + n * (n - 1) * (n - 2) ^ m) := by
  rw [← sum_card_miss_sq, ← sum_card_miss]
  have h1 : ∑ f : Fin m → Fin n, (miss f).card =
      ∑ f ∈ incomplete (m := m) (n := n), (miss f).card := by
    rw [incomplete, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases h : Function.Surjective f
    · simp only [h, not_true_eq_false, ↓reduceIte]
      exact card_eq_zero.2
        (not_nonempty_iff_eq_empty.1 (mt miss_nonempty_iff.1 (not_not.2 h)))
    · simp only [h, not_false_eq_true, ↓reduceIte]
  have h2 : ∑ f ∈ incomplete (m := m) (n := n), (miss f).card ^ 2 ≤
      ∑ f : Fin m → Fin n, (miss f).card ^ 2 :=
    sum_le_sum_of_subset (subset_univ _)
  rw [h1]
  exact (sq_sum_le_card_mul_sum_sq).trans (Nat.mul_le_mul_left _ h2)

/-- **Tail bound.** After `m ≥ n (log n + c)` draws the fraction of incomplete collections is at
most `exp (-c)`. -/
theorem prob_incomplete_le (hn : 0 < n) {c : ℝ} (hm : (n : ℝ) * (Real.log n + c) ≤ m) :
    ((incomplete (m := m) (n := n)).card : ℝ) / (n : ℝ) ^ m ≤ Real.exp (-c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((incomplete (m := m) (n := n)).card : ℝ) ≤ n * ((n : ℝ) - 1) ^ m := by
    have h0 := card_not_surjective_le (m := m) (n := n)
    have : ((incomplete (m := m) (n := n)).card : ℝ) ≤ ((n * (n - 1) ^ m : ℕ) : ℝ) := by
      exact_mod_cast h0
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] at this
  have h2 : ((n : ℝ) - 1) ^ m / (n : ℝ) ^ m ≤ Real.exp (-(m / n)) := by
    rw [← div_pow, show ((n : ℝ) - 1) / n = 1 - 1 / n by field_simp,
      show -((m : ℝ) / n) = m * (-(1 / n)) by ring, Real.exp_natCast_mul]
    have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn']; exact_mod_cast hn
    exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) m
  have h3 : -((m : ℝ) / n) ≤ -(Real.log n + c) := by
    rw [neg_le_neg_iff, le_div_iff₀ hn']; linarith
  calc ((incomplete (m := m) (n := n)).card : ℝ) / (n : ℝ) ^ m
      ≤ n * (((n : ℝ) - 1) ^ m / (n : ℝ) ^ m) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ n * Real.exp (-(Real.log n + c)) :=
        mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 h3)) hn'.le
    _ = Real.exp (-c) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hn']; field_simp

end CouponCollector
