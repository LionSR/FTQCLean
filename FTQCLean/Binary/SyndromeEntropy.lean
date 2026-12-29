/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The cost of biased syndrome bits

If an encoding into a binary cube is injective on `T`, then every
biased output bit incurs an additive cost over `log₂ |T|`. This is
the quadratic (Pinsker) form of the entropy bound. The proof uses
only the scalar exponential bound on a random sign. There is no
independence assumption on the output bits.
-/

open Finset Real

namespace F2

variable {α κ : Type*} [Fintype κ]

/-- The real additive character of the binary field. -/
def realSign (x : F2) : ℝ := (-1 : ℝ) ^ x.val

theorem realSign_le_one (x : F2) : realSign x ≤ 1 := by
  rcases eq_zero_or_eq_one x with rfl | rfl <;> norm_num [realSign, F2, ZMod.val_one]

private theorem cube_exp_le [DecidableEq κ] (u : κ → ℝ) :
    ∑ x : κ → F2, exp (∑ j, u j * realSign (x j)) ≤
      2 ^ Fintype.card κ * exp (∑ j, u j ^ 2 / 2) := by
  classical
  simp_rw [exp_sum]
  rw [← Fintype.prod_sum (fun j (x : F2) => exp (u j * realSign x)),
    ← card_univ (α := κ), ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) ?_
  intro j _
  rw [sum_eq]
  norm_num [realSign, F2, ZMod.val_one]
  have hh := cosh_le_exp_half_sq (u j)
  rw [cosh_eq] at hh
  linarith

private theorem exp_lower (T : Finset α) (z : α → ℝ) (m : ℝ)
    (h : ∑ x ∈ T, z x = #T * m) : #T * exp m ≤ ∑ x ∈ T, exp (z x) := by
  have hl : ∑ x ∈ T, (z x - m + 1) ≤ ∑ x ∈ T, exp (z x - m) :=
    sum_le_sum fun x _ => add_one_le_exp _
  rw [sum_add_distrib, sum_sub_distrib, h, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    sub_self, zero_add, mul_one] at hl
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl (fun x _ => by rw [← exp_add, sub_add_cancel])

/-- **Entropy deficit.** Here `b j` is the signed bias (zero frequency
minus one frequency) of output bit `j` for the uniform input on `T`.
Logarithms are natural, and the constant `1/2` is in nats. -/
theorem log_card_add_bias_sq {T : Finset α} (hT : T.Nonempty)
    {f : α → κ → F2} (hf : Set.InjOn f T)
    (b : κ → ℝ) (hb : ∀ j, ∑ x ∈ T, realSign (f x j) = #T * b j) :
    log #T + (∑ j, b j ^ 2) / 2 ≤ Fintype.card κ * log 2 := by
  classical
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have hm : ∑ x ∈ T, ∑ j, b j * realSign (f x j) = #T * ∑ j, b j ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, hb]
    ring
  have hu : #T * exp (∑ j, b j ^ 2) ≤
      2 ^ Fintype.card κ * exp (∑ j, b j ^ 2 / 2) := by
    refine (exp_lower T (fun x => ∑ j, b j * realSign (f x j)) _ hm).trans ?_
    have hi := sum_image (s := T) (f := fun x => exp (∑ j, b j * realSign (x j))) hf
    rw [← hi]
    exact (sum_le_univ_sum_of_nonneg fun _ => (exp_pos _).le).trans (cube_exp_le b)
  have he := log_le_log (by positivity) hu
  rw [log_mul ht.ne' (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne',
    log_pow, log_exp, log_exp] at he
  simp_rw [div_eq_mul_inv, ← sum_mul] at he
  linarith

/-- A lower bound on the *average* bias suffices. No lower bound on
each coordinate separately is required. -/
theorem log_card_add_mean_bias_sq {T : Finset α} (hT : T.Nonempty)
    {f : α → κ → F2} (hf : Set.InjOn f T)
    {q : ℝ} (hq : 0 ≤ q)
    (hb : #T * (Fintype.card κ * q) ≤ ∑ j, ∑ x ∈ T, realSign (f x j)) :
    log #T + Fintype.card κ * q ^ 2 / 2 ≤ Fintype.card κ * log 2 := by
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  let b (j : κ) := (∑ x ∈ T, realSign (f x j)) / #T
  have he (j : κ) : ∑ x ∈ T, realSign (f x j) = #T * b j :=
    (mul_div_cancel₀ _ ht.ne').symm
  refine le_trans ?_ (log_card_add_bias_sq hT hf b he)
  gcongr
  by_cases hk : Fintype.card κ = 0
  · rw [hk, Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hk' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Nat.pos_of_ne_zero hk
  simp_rw [he, ← mul_sum] at hb
  have hb' := le_of_mul_le_mul_left hb ht
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) b
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  apply le_of_mul_le_mul_left _ hk'
  rw [← mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hb' 2).trans hs

/-- Losing at most a fraction `ε` of the inputs costs at most `ε`
per bit in the unnormalized sum. This variant only needs injectivity
on the surviving set `A`. -/
theorem log_card_of_partial_injection {T A : Finset α} (hT : T.Nonempty)
    (ha : A ⊆ T) {f : α → κ → F2} (hf : Set.InjOn f A)
    {ε q : ℝ} (he : ε < 1) (hsize : (1 - ε) * #T ≤ (#A : ℝ))
    (hb : #T * (Fintype.card κ * q) ≤ ∑ j, ∑ x ∈ T, realSign (f x j)) :
    log ((1 - ε) * #T) + Fintype.card κ * (max 0 (q - ε)) ^ 2 / 2 ≤
      Fintype.card κ * log 2 := by
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  classical
  have hp := mul_pos (sub_pos.mpr he) ht
  have ha' : A.Nonempty := card_pos.mp (by exact_mod_cast hp.trans_le hsize)
  refine le_trans (add_le_add_left (log_le_log hp hsize) _) ?_
  rcases le_total q ε with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
    let b (j : κ) := (∑ x ∈ A, realSign (f x j)) / #A
    have hd := log_card_add_bias_sq ha' hf b (fun j => (mul_div_cancel₀ _
      (hp.trans_le hsize).ne').symm)
    exact le_trans (le_add_of_nonneg_right (by positivity)) hd
  rw [max_eq_right (sub_nonneg.mpr h)]
  refine log_card_add_mean_bias_sq ha' hf (sub_nonneg.mpr h) ?_
  have hd (j : κ) : ∑ x ∈ T, realSign (f x j) ≤
      ∑ x ∈ A, realSign (f x j) + ε * #T := by
    rw [← sum_sdiff ha, add_comm]
    refine add_le_add_right ((sum_le_sum (fun x _ => realSign_le_one (f x j))).trans ?_) _
    rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset ha, Nat.cast_sub (card_le_card ha)]
    linarith
  have hs := hb.trans (sum_le_sum fun j _ => hd j)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  have hn : (#A : ℝ) ≤ #T := by exact_mod_cast card_le_card ha
  have hn' := mul_le_mul_of_nonneg_right hn
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card κ)) (sub_nonneg.mpr h))
  linarith

/-- The same penalty applies to the absolute biases. The proof
relabels bit values independently at each output coordinate. -/
theorem log_card_of_partial_injection_abs {T A : Finset α} (hT : T.Nonempty)
    (ha : A ⊆ T) {f : α → κ → F2} (hf : Set.InjOn f A)
    {ε q : ℝ} (he : ε < 1) (hsize : (1 - ε) * #T ≤ (#A : ℝ))
    (hb : #T * (Fintype.card κ * q) ≤ ∑ j, |∑ x ∈ T, realSign (f x j)|) :
    log ((1 - ε) * #T) + Fintype.card κ * (max 0 (q - ε)) ^ 2 / 2 ≤
      Fintype.card κ * log 2 := by
  let b (j : κ) := ∑ x ∈ T, realSign (f x j)
  let c (j : κ) : F2 := if 0 ≤ b j then 0 else 1
  have hi : Set.InjOn (fun x => f x + c) A :=
    fun _ hx _ hy h => hf hx hy (add_right_cancel h)
  refine log_card_of_partial_injection hT ha hi he hsize (hb.trans_eq ?_)
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, realSign, neg_one_pow_val_add, ← sum_mul]
  change |b j| = b j * realSign (c j)
  by_cases hh : 0 ≤ b j
  · simp [c, hh, realSign, abs_of_nonneg hh]
  rw [abs_of_neg (lt_of_not_ge hh)]
  norm_num [c, hh, realSign, F2, ZMod.val_one]

end F2
