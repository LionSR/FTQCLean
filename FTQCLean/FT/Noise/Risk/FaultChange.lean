/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Transferring a bounded test between independent fault laws

The second moment of the likelihood ratio is a product of one-site
chi-squared factors. This gives a finite lower bound on the success
probability under one law from any lower bound under another law.
Deterministic sites may be left unchanged.
-/

open Finset Real

variable {β : Type*} [Fintype β] [DecidableEq β] {p q : β → ℝ}

private theorem factor {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : b = a ∨ 0 < a ∧ a < 1) :
    b ^ 2 / a + (1 - b) ^ 2 / (1 - a) = 1 + (b - a) ^ 2 / (a * (1 - a)) := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have : b = 0 := h.resolve_right (by simp)
    norm_num [this]
  rcases ha'.eq_or_lt with ha' | ha'
  · subst a
    have : b = 1 := h.resolve_right (by simp)
    norm_num [this]
  have ha'' := sub_pos.2 ha'
  field_simp
  ring

/-- A finite change of measure for independent flags. The new law
must agree with the old law at deterministic sites. -/
theorem sum_faultWeight_change (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (h : ∀ j, q j = p j ∨ 0 < p j ∧ p j < 1)
    {f : Finset β → ℝ} (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) :
    (∑ x, faultWeight q x * f x) ^ 2 ≤
      (∑ x, faultWeight p x * f x) * ∏ j, (1 + (q j - p j) ^ 2 / (p j * (1 - p j))) := by
  let v (a : β → ℝ) (j : β) (b : Bool) := if b then a j else 1 - a j
  let g (j : β) (b : Bool) := v q j b ^ 2 / v p j b
  have h0 (j b) : 0 ≤ v p j b := by
    unfold v
    split
    · exact hp j
    exact sub_nonneg.2 (hp' j)
  have hproduct (j b) : v q j b ^ 2 = v p j b * g j b := by
    by_cases he : v p j b = 0
    · have hv : v q j b = 0 := by
        rcases h j with hh | hh
        · simpa [v, hh] using he
        have : 0 < v p j b := by
          unfold v
          split
          · exact hh.1
          exact sub_pos.2 hh.2
        exact (this.ne' he).elim
      rw [hv, he, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    unfold g
    rw [mul_div_cancel₀ _ he]
  have h1 (j) : g j true + g j false = 1 + (q j - p j) ^ 2 / (p j * (1 - p j)) :=
    factor (hp j) (hp' j) (h j)
  simp_rw [← h1]
  rw [← sum_prod_mem]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (faultWeight_nonneg hp hp' x) (hf x))
    (fun x _ => prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (h0 _ _)) ?_
  intro x _
  have hw (a : β → ℝ) : faultWeight a x = ∏ j, v a j (decide (j ∈ x)) := by
    simp [faultWeight_eq_prod, v]
  rw [mul_pow, mul_right_comm (faultWeight p x), hw q, hw p, ← prod_pow, ← prod_mul_distrib]
  simp_rw [hproduct]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hf x, hf' x])
    (prod_nonneg fun i _ => mul_nonneg (h0 _ _) (div_nonneg (sq_nonneg _) (h0 _ _)))

/-- Exponential form, keeping the individual Bernoulli variances. -/
theorem sum_faultWeight_change_exp (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (h : ∀ j, q j = p j ∨ 0 < p j ∧ p j < 1)
    {f : Finset β → ℝ} (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) :
    (∑ x, faultWeight q x * f x) ^ 2 *
      exp (-(∑ j, (q j - p j) ^ 2 / (p j * (1 - p j)))) ≤ ∑ x, faultWeight p x * f x := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), exp_sum]
  refine (sum_faultWeight_change hp hp' h hf hf').trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun x _ => mul_nonneg (faultWeight_nonneg hp hp' x) (hf x)))
  refine prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (div_nonneg (sq_nonneg _)
    (mul_nonneg (hp i) (sub_nonneg.2 (hp' i))))) fun i _ => ?_
  rw [add_comm]
  exact add_one_le_exp _
