/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The birthday problem

Throw `k` balls independently and uniformly into `n` bins (`k` people, `n` birthdays). All
`n ^ k` outcomes `f : Fin k → Fin n` are equally likely.

* `Birthday.card_injective`: exactly `n (n - 1) ⋯ (n - k + 1)` outcomes have no collision;
* `Birthday.probDistinct_eq`: hence `P(no collision) = ∏_{i<k} (1 - i/n)`;
* `Birthday.probDistinct_le_exp`: `P(no collision) ≤ exp (-k (k - 1) / (2 n))`;
* `Birthday.probCollision_le`: the union bound `P(collision) ≤ k (k - 1) / (2 n)`;
* `Birthday.twentyThree`: with `365` days, `23` people share a birthday with probability
  `> 1/2`.
-/

open Finset

namespace Birthday

/-- Collision-free outcomes are the injections. -/
theorem card_injective (k n : ℕ) :
    (univ.filter fun f : Fin k → Fin n => Function.Injective f).card = n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem descFactorial_cast (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases hk : k ≤ n
    · rw [Nat.cast_sub hk]
    · have : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [← ih, this]; simp

theorem sum_range_mul_two (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) * 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

/-- Probability that `k` uniform birthdays among `n` days are distinct. -/
noncomputable def probDistinct (k n : ℕ) : ℝ :=
  ((univ.filter fun f : Fin k → Fin n => Function.Injective f).card : ℝ) /
    (Fintype.card (Fin k → Fin n) : ℝ)

theorem probDistinct_eq (k n : ℕ) (hn : 0 < n) :
    probDistinct k n = ∏ i ∈ range k, (1 - (i : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [probDistinct, card_injective, descFactorial_cast, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, ← card_range k, ← prod_const, card_range, ← prod_div_distrib]
  exact prod_congr rfl fun i _ => by field_simp

/-- **Exponential bound** on avoiding collisions. -/
theorem probDistinct_le_exp (k n : ℕ) (hn : 0 < n) :
    probDistinct k n ≤ Real.exp (-(k * (k - 1) / (2 * n) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hk : k ≤ n
  · rw [probDistinct_eq k n hn]
    have hsum : ∑ i ∈ range k, (i : ℝ) / n = k * (k - 1) / (2 * n) := by
      rw [← sum_div]
      have h2 := sum_range_mul_two k
      field_simp; linarith
    rw [← hsum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i hi => ?_) fun i _ => ?_
    · have := mem_range.mp hi
      rw [sub_nonneg, div_le_one hn']; exact_mod_cast (by omega : i ≤ n)
    · have := Real.add_one_le_exp (-((i : ℝ) / n)); linarith
  · have : probDistinct k n = 0 := by
      rw [probDistinct, card_injective, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [this]; exact (Real.exp_pos _).le

theorem one_sub_prod_le {s : Finset ℕ} (x : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have hp : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      prod_nonneg fun i hi => sub_nonneg.mpr (h1 i (mem_insert_of_mem hi))
    have hp1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      prod_le_one₀ (fun i hi => sub_nonneg.mpr (h1 i (mem_insert_of_mem hi)))
        fun i hi => by linarith [h0 i (mem_insert_of_mem hi)]
    have := h0 a (mem_insert_self a s)
    nlinarith

/-- **Union bound**: `P(collision) ≤ k (k - 1) / (2 n)`. -/
theorem probCollision_le (k n : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    1 - probDistinct k n ≤ k * (k - 1) / (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [probDistinct_eq k n hn]
  refine (one_sub_prod_le _ (fun i _ => by positivity) fun i hi => ?_).trans (le_of_eq ?_)
  · have := mem_range.mp hi
    rw [div_le_one hn']; exact_mod_cast (by omega : i ≤ n)
  · rw [← sum_div]
    have h2 := sum_range_mul_two k
    field_simp; linarith

/-- **The birthday paradox**: among `23` people, two share a birthday with probability `> 1/2`. -/
theorem twentyThree : 1 / 2 < 1 - probDistinct 23 365 := by
  have h := probDistinct_le_exp 23 365 (by norm_num)
  have hlog : Real.log 2 < 23 * (23 - 1) / (2 * 365) :=
    Real.log_two_lt_d9.trans (by norm_num)
  have : Real.exp (-((23 : ℕ) * ((23 : ℕ) - 1) / (2 * (365 : ℕ)) : ℝ)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_lt_exp.mpr (by push_cast; linarith)
  linarith

end Birthday
