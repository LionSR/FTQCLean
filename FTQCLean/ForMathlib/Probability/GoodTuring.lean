/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic

/-!
# The Good–Turing estimate of the missing mass

Draw `n` i.i.d. samples `s₁, …, sₙ` from a distribution `p` on a finite alphabet. The **missing
mass** `M₀ = ∑_{a unseen} p_a` is the probability of the symbols not yet observed, and `N₁` is
the number of symbols seen exactly once. The Good–Turing estimate of `M₀` is `N₁ / n`.

Expectations are exact sums over the sample space `Fin n → Ω` with weight `∏ᵢ p(sᵢ)`
(`GoodTuring.E`).

* `GoodTuring.E_M0` : `E[M₀] = ∑ₐ pₐ (1 - pₐ)ⁿ`.
* `GoodTuring.E_N1` : `E[N₁] = ∑ₐ n pₐ (1 - pₐ)ⁿ⁻¹`.
* `GoodTuring.bias_eq` : `E[N₁]/n - E[M₀] = ∑ₐ pₐ² (1 - pₐ)ⁿ⁻¹`.
* `GoodTuring.bias_nonneg`, `GoodTuring.bias_le` : `0 ≤ E[N₁]/n - E[M₀] ≤ 1/n`, because
  `n p (1-p)ⁿ⁻¹` is one term of the binomial expansion of `(p + (1-p))ⁿ = 1`.

The bound holds uniformly over all distributions, whatever the alphabet size.

## References

* I. J. Good, *The population frequencies of species and the estimation of population
  parameters*, Biometrika 40 (1953).
* D. McAllester and R. E. Schapire, *On the convergence rate of Good–Turing estimators*,
  COLT (2000).
-/

open Finset

namespace GoodTuring

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (n : ℕ)

/-- The probability of the sample `s`. -/
def w (s : Fin n → Ω) : ℝ := ∏ i, p (s i)

/-- Expectation over `n` i.i.d. samples. -/
def E (f : (Fin n → Ω) → ℝ) : ℝ := ∑ s, w p n s * f s

/-- The number of occurrences of `a` in `s`. -/
def cnt {n : ℕ} (s : Fin n → Ω) (a : Ω) : ℕ := #(univ.filter fun i => s i = a)

/-- The missing mass. -/
def M0 {n : ℕ} (s : Fin n → Ω) : ℝ := ∑ a, if cnt s a = 0 then p a else 0

/-- The number of symbols seen exactly once. -/
def N1 {n : ℕ} (s : Fin n → Ω) : ℝ := ∑ a, if cnt s a = 1 then 1 else 0

omit [DecidableEq Ω] in
lemma sum_prod (g : Fin n → Ω → ℝ) : ∑ s : Fin n → Ω, ∏ i, g i (s i) = ∏ i, ∑ ω, g i ω :=
  (Fintype.prod_sum g).symm

omit [Fintype Ω] in
lemma ind_cnt_zero {n : ℕ} (s : Fin n → Ω) (a : Ω) :
    (if cnt s a = 0 then (1 : ℝ) else 0) = ∏ i, if s i = a then 0 else 1 := by
  by_cases h : ∀ i, s i ≠ a
  · have : cnt s a = 0 := by
      rw [cnt, card_eq_zero, filter_eq_empty_iff]; exact fun i _ => h i
    simp only [this, ↓reduceIte]
    exact (prod_eq_one fun i _ => by simp only [h i, ↓reduceIte]).symm
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : cnt s a ≠ 0 := by
      rw [cnt, ← pos_iff_ne_zero, card_pos]; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    simp only [this, ↓reduceIte]
    exact (prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])).symm

/-- The factor of the `j`-th term in the decomposition of `[cnt = 1]`. -/
def h {n : ℕ} (a : Ω) (j i : Fin n) (ω : Ω) : ℝ :=
  if i = j then (if ω = a then 1 else 0) else (if ω = a then 0 else 1)

omit [Fintype Ω] in
lemma prod_h {n : ℕ} (s : Fin n → Ω) (a : Ω) (j : Fin n) :
    ∏ i, h a j i (s i) = if ∀ i, (s i = a ↔ i = j) then 1 else 0 := by
  have key : ∀ i, h a j i (s i) = if (s i = a ↔ i = j) then 1 else 0 := by
    intro i
    unfold h
    by_cases hij : i = j <;> by_cases hs : s i = a <;> simp [hij, hs]
  simp only [key]
  by_cases hall : ∀ i, (s i = a ↔ i = j)
  · rw [prod_eq_one fun i _ => by simp [hall i]]
    simp [hall]
  · simp only [hall, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    exact prod_eq_zero (mem_univ i) (by simp [hi])

omit [Fintype Ω] in
lemma ind_cnt_one {n : ℕ} (s : Fin n → Ω) (a : Ω) :
    (if cnt s a = 1 then (1 : ℝ) else 0) = ∑ j, ∏ i, h a j i (s i) := by
  simp only [prod_h]
  rw [sum_boole]
  set F := univ.filter fun i => s i = a
  have hset : (univ.filter fun j => ∀ i, (s i = a ↔ i = j)) = univ.filter fun j => F = {j} := by
    refine filter_congr fun j _ => ?_
    rw [Finset.ext_iff]
    simp only [F, mem_filter, mem_univ, true_and, mem_singleton]
  rw [hset]
  by_cases h1 : cnt s a = 1
  · obtain ⟨j₀, hj₀⟩ := card_eq_one.mp h1
    simp only [h1, ↓reduceIte]
    have : (univ.filter fun j => F = {j}) = {j₀} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      change F = {j₀} at hj₀
      rw [hj₀]
      exact singleton_inj.trans eq_comm
    rw [this, card_singleton, Nat.cast_one]
  · simp only [h1, ↓reduceIte]
    have : (univ.filter fun j => F = {j}) = ∅ := by
      rw [filter_eq_empty_iff]
      intro j _ hj
      exact h1 (by rw [cnt]; change #F = 1; rw [hj, card_singleton])
    rw [this, card_empty, Nat.cast_zero]

variable {p}

lemma sum_ne (hp : ∑ ω, p ω = 1) (a : Ω) :
    ∑ ω, p ω * (if ω = a then 0 else 1) = 1 - p a := by
  have : ∀ ω, p ω * (if ω = a then 0 else 1) = p ω - if ω = a then p ω else 0 := by
    intro ω; split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hp]

lemma sum_eq (a : Ω) : ∑ ω, p ω * (if ω = a then 1 else 0) = p a := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

lemma E_ind_zero (hp : ∑ ω, p ω = 1) (a : Ω) :
    ∑ s, w p n s * (if cnt s a = 0 then 1 else 0) = (1 - p a) ^ n := by
  simp only [ind_cnt_zero, w, ← prod_mul_distrib]
  rw [sum_prod n fun _ ω => p ω * (if ω = a then 0 else 1)]
  simp only [sum_ne hp, prod_const, card_univ, Fintype.card_fin]

lemma prod_ite_one (j : Fin n) (x y : ℝ) :
    ∏ i, (if i = j then x else y) = x * y ^ (n - 1) := by
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have h1 : ∀ i ∈ univ.erase j, (if i = j then x else y) = y := fun i hi => by
    simp [ne_of_mem_erase hi]
  rw [prod_congr rfl h1, prod_const, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin]
  simp

lemma E_ind_one (hp : ∑ ω, p ω = 1) (a : Ω) :
    ∑ s, w p n s * (if cnt s a = 1 then 1 else 0) = n * (p a * (1 - p a) ^ (n - 1)) := by
  simp only [ind_cnt_one, mul_sum]
  rw [sum_comm]
  have : ∀ j : Fin n, ∑ s : Fin n → Ω, w p n s * ∏ i, h a j i (s i) =
      p a * (1 - p a) ^ (n - 1) := by
    intro j
    simp only [w, ← prod_mul_distrib]
    rw [sum_prod n fun i ω => p ω * h a j i ω]
    have hf : ∀ i, ∑ ω, p ω * h a j i ω = if i = j then p a else 1 - p a := by
      intro i
      unfold h
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact sum_eq a
      · simp only [hij, ↓reduceIte]; exact sum_ne hp a
    simp only [hf]
    exact prod_ite_one n j _ _
  rw [sum_congr rfl fun j _ => this j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Expected missing mass.** -/
theorem E_M0 (hp : ∑ ω, p ω = 1) : E p n (M0 p) = ∑ a, p a * (1 - p a) ^ n := by
  unfold E M0
  have : ∀ s : Fin n → Ω, w p n s * ∑ a, (if cnt s a = 0 then p a else 0) =
      ∑ a, p a * (w p n s * if cnt s a = 0 then 1 else 0) := by
    intro s; rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; split_ifs <;> ring
  simp only [this]
  rw [sum_comm]
  simp only [← mul_sum, E_ind_zero n hp]

/-- **Expected number of singletons.** -/
theorem E_N1 (hp : ∑ ω, p ω = 1) :
    E p n N1 = ∑ a, n * (p a * (1 - p a) ^ (n - 1)) := by
  unfold E N1
  simp only [mul_sum]
  rw [sum_comm]
  simp only [E_ind_one n hp]

/-- The bias of the Good–Turing estimate. -/
theorem bias_eq (hp : ∑ ω, p ω = 1) (hn : 0 < n) :
    E p n N1 / n - E p n (M0 p) = ∑ a, p a ^ 2 * (1 - p a) ^ (n - 1) := by
  rw [E_N1 n hp, E_M0 n hp, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

/-- `n p (1 - p)ⁿ⁻¹ ≤ 1` for `p ∈ [0, 1]`. -/
lemma mul_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hn : 0 < n) :
    n * (x * (1 - x) ^ (n - 1)) ≤ 1 := by
  have h := add_pow x (1 - x) n
  rw [add_sub_cancel, one_pow] at h
  have hle := single_le_sum (f := fun k => x ^ k * (1 - x) ^ (n - k) * (n.choose k))
    (fun k _ => by have := sub_nonneg.mpr h1; positivity) (mem_range.mpr (by omega : 1 < n + 1))
  rw [← h] at hle
  simp only [pow_one, Nat.choose_one_right] at hle
  linarith

theorem bias_nonneg (hp : ∑ ω, p ω = 1) (hn : 0 < n) (hp1 : ∀ a, p a ≤ 1) :
    0 ≤ E p n N1 / n - E p n (M0 p) := by
  rw [bias_eq n hp hn]
  exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr (hp1 a)) _)

/-- **Good–Turing.** The bias of `N₁ / n` as an estimate of the missing mass is at most `1/n`. -/
theorem bias_le (hp : ∑ ω, p ω = 1) (hn : 0 < n) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) :
    E p n N1 / n - E p n (M0 p) ≤ 1 / n := by
  rw [bias_eq n hp hn]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ∑ a, p a ^ 2 * (1 - p a) ^ (n - 1) ≤ ∑ a, p a * (1 / n) := by
        refine sum_le_sum fun a _ => ?_
        have := mul_pow_le n (hp0 a) (hp1 a) hn
        rw [sq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 a)
        rw [le_div_iff₀ hnpos]
        linarith
    _ = 1 / n := by rw [← sum_mul, hp, one_mul]

end GoodTuring
