/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.BlockCoding
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The method of types

The *type* of a sequence `x : Fin n → α` is its vector of letter counts. Sequences of one type
`c` form the *type class* `T_c`.

## Main results

* `MethodOfTypes.card_types_le`: there are at most `(n+1)^|α|` types.
* `MethodOfTypes.prod_eq_prod_pow`: an i.i.d. probability depends only on the type.
* `MethodOfTypes.card_typeClass_mul_prod_pow_le`: `|T_c| ∏ c_a^{c_a} ≤ n^n` (multinomial bound).
* `MethodOfTypes.card_typeClass_le_exp`: `|T_c| ≤ exp(n H(c/n))`.
* `MethodOfTypes.sum_typeClass_iid_le_exp`: `Pⁿ(T_c) ≤ exp(-n D(c/n ‖ P))`.
-/

open Finset Real NoiselessCoding

namespace MethodOfTypes

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The number of occurrences of the letter `a` in `x`. -/
def count (x : Fin n → α) (a : α) : ℕ := #(univ.filter fun i => x i = a)

theorem sum_count (x : Fin n → α) : ∑ a, count x a = n := by
  unfold count
  rw [← card_eq_sum_card_fiberwise (fun i _ => mem_univ (x i)), card_univ,
    Fintype.card_fin]

omit [Fintype α] in
theorem count_le (x : Fin n → α) (a : α) : count x a ≤ n :=
  (card_le_univ _).trans (by simp)

/-- The type class of `c`: all sequences with letter counts `c`. -/
def typeClass (n : ℕ) (c : α → ℕ) : Finset (Fin n → α) := univ.filter fun x => count x = c

/-- **Number of types.** At most `(n+1)^|α|` count vectors occur. -/
theorem card_types_le : #(univ.image (count (n := n) (α := α))) ≤ (n + 1) ^ Fintype.card α := by
  have : univ.image (count (n := n) (α := α)) ⊆ Fintype.piFinset fun _ => range (n + 1) := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    exact Fintype.mem_piFinset.2 fun a => mem_range.2 (Nat.lt_succ_of_le (count_le x a))
  refine (card_le_card this).trans (le_of_eq ?_)
  simp

/-- An i.i.d. probability depends only on the type. -/
theorem prod_eq_prod_pow {M : Type*} [CommMonoid M] (p : α → M) (x : Fin n → α) :
    ∏ i, p (x i) = ∏ a, p a ^ count x a := by
  rw [← prod_fiberwise' univ x p]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_const, count]

/-- The type-class probability bound: `|T_c| · ∏ (c_a/n)^{c_a} ≤ 1`. -/
theorem card_typeClass_mul_prod_le (c : α → ℕ) (hc : ∑ a, c a = n) :
    (#(typeClass n c) : ℝ) * ∏ a, ((c a : ℝ) / n) ^ c a ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc0 : ∀ a, c a = 0 := fun a => by
      have := single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a)
      omega
    simp only [hc0, pow_zero, prod_const_one, mul_one, Nat.cast_le_one]
    exact (card_le_univ _).trans (by simp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p : α → ℝ := fun a => (c a : ℝ) / n with hp
  have hp1 : ∑ a, p a = 1 := by
    rw [hp, ← sum_div, div_eq_one_iff_eq hn'.ne']
    exact_mod_cast hc
  have hp0 : ∀ a, 0 ≤ p a := fun a => by positivity
  have key : ∑ x ∈ typeClass n c, DiscreteEntropy.iid p x = #(typeClass n c) * ∏ a, p a ^ c a := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [DiscreteEntropy.iid, prod_eq_prod_pow, (mem_filter.1 hx).2]
  rw [← key, ← DiscreteEntropy.sum_iid (M := Fin n) hp1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
    prod_nonneg fun i _ => hp0 (x i)

/-- **Multinomial bound.** `|T_c| · ∏ c_a^{c_a} ≤ n^n`. -/
theorem card_typeClass_mul_prod_pow_le (c : α → ℕ) (hc : ∑ a, c a = n) :
    #(typeClass n c) * ∏ a, c a ^ c a ≤ n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc0 : ∀ a, c a = 0 := fun a => by
      have := single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a)
      omega
    simp only [hc0, pow_zero, prod_const_one, mul_one]
    exact (card_le_univ _).trans (by simp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := card_typeClass_mul_prod_le c hc
  simp_rw [div_pow] at h
  rw [prod_div_distrib, prod_pow_eq_pow_sum, hc, mul_div_assoc', div_le_one (by positivity)] at h
  exact_mod_cast h

omit [DecidableEq α] in
/-- `∏ (c_a/n)^{c_a} = exp(-n H(c/n))`. -/
theorem prod_pow_eq_exp {c : α → ℕ} (hc : ∑ a, c a = n) :
    ∏ a, ((c a : ℝ) / n) ^ c a = exp (-(n * DiscreteEntropy.H fun a => (c a : ℝ) / n)) := by
  rw [DiscreteEntropy.H, mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun a _ => ?_
  rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
  · simp [h0]
  · have hn : (0 : ℝ) < n := by
      have : c a ≤ n := hc ▸ single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a)
      exact_mod_cast hpos.trans_le this
    have hca : (0 : ℝ) < (c a : ℝ) / n := by
      have : (0 : ℝ) < c a := by exact_mod_cast hpos
      positivity
    rw [← rpow_natCast, rpow_def_of_pos hca, negMulLog]
    congr 1
    field_simp

/-- **Type-class size.** `|T_c| ≤ exp(n · H(c/n))` (entropy in nats). -/
theorem card_typeClass_le_exp (c : α → ℕ) (hc : ∑ a, c a = n) :
    (#(typeClass n c) : ℝ) ≤ exp (n * DiscreteEntropy.H fun a => (c a : ℝ) / n) := by
  have h := card_typeClass_mul_prod_le c hc
  rw [prod_pow_eq_exp hc] at h
  have := mul_le_mul_of_nonneg_right h (exp_pos (n * DiscreteEntropy.H fun a => (c a : ℝ) / n)).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] at this

/-- The i.i.d. probability of the type class `T_c`. -/
theorem sum_typeClass_iid (c : α → ℕ) (P : α → ℝ) :
    ∑ x ∈ typeClass n c, DiscreteEntropy.iid P x = #(typeClass n c) * ∏ a, P a ^ c a := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [DiscreteEntropy.iid, prod_eq_prod_pow, (mem_filter.1 hx).2]

/-- **Type-class probability, product form.** For any `P ≥ 0`, with `Q = c/n`,
`Pⁿ(T_c) · ∏ Q_a^{c_a} ≤ ∏ P_a^{c_a}`. -/
theorem sum_typeClass_iid_mul_le (c : α → ℕ) (hc : ∑ a, c a = n) {P : α → ℝ}
    (hP : ∀ a, 0 ≤ P a) :
    (∑ x ∈ typeClass n c, DiscreteEntropy.iid P x) * ∏ a, ((c a : ℝ) / n) ^ c a ≤ ∏ a,
        P a ^ c a := by
  rw [sum_typeClass_iid, mul_comm _ (∏ a, P a ^ c a), mul_assoc]
  have h := card_typeClass_mul_prod_le c hc
  have h0 : 0 ≤ ∏ a, P a ^ c a := prod_nonneg fun a _ => pow_nonneg (hP a) _
  calc (∏ a, P a ^ c a) * ((#(typeClass n c) : ℝ) * ∏ a, ((c a : ℝ) / n) ^ c a)
      ≤ (∏ a, P a ^ c a) * 1 := mul_le_mul_of_nonneg_left h h0
    _ = ∏ a, P a ^ c a := mul_one _

/-- Relative entropy `D(Q ‖ P) = ∑ Q log (Q / P)` in nats. -/
noncomputable def klDiv (Q P : α → ℝ) : ℝ := ∑ a, Q a * log (Q a / P a)

/-- **Sanov-type bound.** For a distribution `P > 0` and a type `c` with `Q = c/n`,
`Pⁿ(T_c) ≤ exp(-n D(Q ‖ P))`. -/
theorem sum_typeClass_iid_le_exp (c : α → ℕ) (hc : ∑ a, c a = n) {P : α → ℝ}
    (hP : ∀ a, 0 < P a) :
    ∑ x ∈ typeClass n c, DiscreteEntropy.iid P x ≤
      exp (-(n * klDiv (fun a => (c a : ℝ) / n) P)) := by
  have h := sum_typeClass_iid_mul_le c hc fun a => (hP a).le
  have hQ : ∀ a, 0 < c a → (0 : ℝ) < (c a : ℝ) / n := fun a hpos => by
    have hcn : c a ≤ n := hc ▸ single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a)
    have : (0 : ℝ) < c a := by exact_mod_cast hpos
    have : (0 : ℝ) < n := by exact_mod_cast hpos.trans_le hcn
    positivity
  have hpow : ∀ (R : α → ℝ), (∀ a, 0 < c a → 0 < R a) →
      ∏ a, R a ^ c a = exp (∑ a, (c a : ℝ) * log (R a)) := by
    intro R hR
    rw [exp_sum]
    refine prod_congr rfl fun a _ => ?_
    rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
    · simp [h0]
    · rw [← rpow_natCast, rpow_def_of_pos (hR a hpos), mul_comm]
  rw [hpow _ hQ, hpow _ fun a _ => hP a] at h
  have hkl : -(n * klDiv (fun a => (c a : ℝ) / n) P) =
      ∑ a, (c a : ℝ) * log (P a) - ∑ a, (c a : ℝ) * log ((c a : ℝ) / n) := by
    rw [klDiv, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
    · simp [h0]
    · have hQa := hQ a hpos
      have hn : (n : ℝ) ≠ 0 := by
        intro hn
        rw [hn, div_zero] at hQa
        exact lt_irrefl _ hQa
      rw [log_div hQa.ne' (hP a).ne']
      field_simp
      ring
  rw [hkl, exp_sub, le_div_iff₀ (exp_pos _)]
  exact h

end MethodOfTypes
