/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Shannon entropy of finite distributions

Basic inequalities for the (natural-log) Shannon entropy `H(p) = ∑ -p log p` of a probability
vector on a finite type, and for joint distributions `p : α × β → ℝ`.

## Main results

* `DiscreteEntropy.gibbs`: Gibbs' inequality `H(p) ≤ -∑ p log q` for subnormalised `q`.
* `DiscreteEntropy.H_le_log_card`: `H(p) ≤ log |ι|`.
* `DiscreteEntropy.H_le_H_fst_add_H_snd`: subadditivity `H(X,Y) ≤ H(X) + H(Y)`.
* `DiscreteEntropy.H_snd_le_H`: `H(Y) ≤ H(X,Y)`, so conditional entropy is nonnegative.
* `DiscreteEntropy.fano`: **Fano's inequality** `H(X|Y) ≤ h(Pₑ) + Pₑ log(|α| - 1)` for any
  estimator `g : β → α` of `X` from `Y`, with error probability `Pₑ = P(X ≠ g Y)`.
-/

open Finset Real

namespace DiscreteEntropy

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

/-- Shannon entropy in nats. -/
noncomputable def H (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

/-- First marginal of a joint distribution. -/
def fst (p : α × β → ℝ) (a : α) : ℝ := ∑ b, p (a, b)

/-- Second marginal of a joint distribution. -/
def snd (p : α × β → ℝ) (b : β) : ℝ := ∑ a, p (a, b)

/-- Termwise Gibbs: `-x log x + x log y ≤ y - x`, provided `y > 0` wherever `x > 0`. -/
theorem negMulLog_add_mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x → 0 < y) :
    negMulLog x + x * log y ≤ y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy]
  · have hy := hxy hx
    have h1 := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h1
    have h2 : x * (log y - log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : x * (y / x - 1) = y - x := by field_simp
    rw [negMulLog]
    linarith

theorem H_nonneg {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : 0 ≤ H p :=
  sum_nonneg fun i _ =>
    negMulLog_nonneg (hp0 i) (hp1 ▸ single_le_sum (fun j _ => hp0 j) (mem_univ i))

/-- **Gibbs' inequality.** -/
theorem gibbs {p q : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i ≤ 1) (hpq : ∀ i, 0 < p i → 0 < q i) :
    H p ≤ -∑ i, p i * log (q i) := by
  have := sum_le_sum fun i (_ : i ∈ univ) => negMulLog_add_mul_log_le (hp0 i) (hq0 i) (hpq i)
  rw [sum_add_distrib, sum_sub_distrib, hp1] at this
  unfold H
  linarith

/-- The uniform distribution maximises entropy: `H(p) ≤ log |ι|`. -/
theorem H_le_log_card [Nonempty ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    H p ≤ log (Fintype.card ι) := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := gibbs (q := fun _ => 1 / (Fintype.card ι : ℝ)) hp0 hp1 (fun _ => by positivity)
    (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hK.ne']))
    (fun _ _ => by positivity)
  rw [← sum_mul, hp1, one_div, log_inv] at this
  linarith

section Joint

variable {p : α × β → ℝ}

theorem sum_mul_fst (p : α × β → ℝ) (f : α → ℝ) :
    ∑ x, p x * f x.1 = ∑ a, fst p a * f a := by
  rw [Fintype.sum_prod_type]
  simp_rw [fst, sum_mul]

theorem sum_mul_snd (p : α × β → ℝ) (f : β → ℝ) :
    ∑ x, p x * f x.2 = ∑ b, snd p b * f b := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [snd, sum_mul]

theorem sum_fst (p : α × β → ℝ) : ∑ a, fst p a = ∑ x, p x := by
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_snd (p : α × β → ℝ) : ∑ b, snd p b = ∑ x, p x := by
  rw [Fintype.sum_prod_type, sum_comm]
  rfl

omit [Fintype α] in
theorem le_fst (hp0 : ∀ x, 0 ≤ p x) (a : α) (b : β) : p (a, b) ≤ fst p a :=
  single_le_sum (f := fun b => p (a, b)) (fun b _ => hp0 (a, b)) (mem_univ b)

omit [Fintype β] in
theorem le_snd (hp0 : ∀ x, 0 ≤ p x) (a : α) (b : β) : p (a, b) ≤ snd p b :=
  single_le_sum (f := fun a => p (a, b)) (fun a _ => hp0 (a, b)) (mem_univ a)

omit [Fintype α] in
theorem fst_nonneg (hp0 : ∀ x, 0 ≤ p x) (a : α) : 0 ≤ fst p a :=
  sum_nonneg fun b _ => hp0 (a, b)

omit [Fintype β] in
theorem snd_nonneg (hp0 : ∀ x, 0 ≤ p x) (b : β) : 0 ≤ snd p b :=
  sum_nonneg fun a _ => hp0 (a, b)

omit [Fintype α] [Fintype β] in
theorem H_eq_sum_mul_neg_log (q : ι → ℝ) : H q = ∑ i, q i * -log (q i) :=
  sum_congr rfl fun i _ => by rw [negMulLog]; ring

/-- **Subadditivity.** `H(X,Y) ≤ H(X) + H(Y)`. -/
theorem H_le_H_fst_add_H_snd (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    H p ≤ H (fst p) + H (snd p) := by
  have key := gibbs (q := fun x => fst p x.1 * snd p x.2) hp0 hp1
    (fun x => mul_nonneg (fst_nonneg hp0 _) (snd_nonneg hp0 _))
    (le_of_eq (by rw [Fintype.sum_prod_type, ← sum_mul_sum, sum_fst, sum_snd, hp1, one_mul]))
    (fun x hx => mul_pos (hx.trans_le (le_fst hp0 x.1 x.2))
      (hx.trans_le (le_snd hp0 x.1 x.2)))
  have hsum : ∑ x, p x * log (fst p x.1 * snd p x.2) =
      ∑ x, p x * log (fst p x.1) + ∑ x, p x * log (snd p x.2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (hp0 x).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [log_mul (h.trans_le (le_fst hp0 x.1 x.2)).ne' (h.trans_le (le_snd hp0 x.1 x.2)).ne',
        mul_add]
  rw [hsum, sum_mul_fst p (fun a => log (fst p a)),
    sum_mul_snd p (fun b => log (snd p b))] at key
  rw [H_eq_sum_mul_neg_log (fst p), H_eq_sum_mul_neg_log (snd p)]
  simp only [mul_neg, sum_neg_distrib]
  linarith

/-- `H(Y) ≤ H(X,Y)`: conditional entropy `H(X|Y) = H(X,Y) - H(Y)` is nonnegative. -/
theorem H_snd_le_H (hp0 : ∀ x, 0 ≤ p x) : H (snd p) ≤ H p := by
  rw [H_eq_sum_mul_neg_log (snd p), ← sum_mul_snd]
  refine sum_le_sum fun x _ => ?_
  rcases (hp0 x).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [negMulLog, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) h.le
    exact log_le_log h (le_snd hp0 x.1 x.2)

/-- `H(X) ≤ H(X,Y)`. -/
theorem H_fst_le_H (hp0 : ∀ x, 0 ≤ p x) : H (fst p) ≤ H p := by
  rw [H_eq_sum_mul_neg_log (fst p), ← sum_mul_fst]
  refine sum_le_sum fun x _ => ?_
  rcases (hp0 x).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [negMulLog, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) h.le
    exact log_le_log h (le_fst hp0 x.1 x.2)

/-- Mutual information `I(X;Y) = H(X) + H(Y) - H(X,Y)`. -/
noncomputable def mutualInfo (p : α × β → ℝ) : ℝ := H (fst p) + H (snd p) - H p

theorem mutualInfo_nonneg (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) : 0 ≤ mutualInfo p := by
  have := H_le_H_fst_add_H_snd hp0 hp1
  unfold mutualInfo
  linarith

theorem mutualInfo_le_H_fst (hp0 : ∀ x, 0 ≤ p x) : mutualInfo p ≤ H (fst p) := by
  have := H_snd_le_H hp0
  unfold mutualInfo
  linarith

theorem mutualInfo_le_H_snd (hp0 : ∀ x, 0 ≤ p x) : mutualInfo p ≤ H (snd p) := by
  have := H_fst_le_H hp0
  unfold mutualInfo
  linarith

/-- Error probability `P(X ≠ g Y)` of the estimator `g`. -/
def err [DecidableEq α] (p : α × β → ℝ) (g : β → α) : ℝ :=
  ∑ x ∈ univ.filter (fun x : α × β => x.1 ≠ g x.2), p x

theorem one_sub_err [DecidableEq α] (hp1 : ∑ x, p x = 1) (g : β → α) :
    1 - err p g = ∑ x ∈ univ.filter (fun x : α × β => ¬ x.1 ≠ g x.2), p x := by
  rw [← hp1, err, ← sum_filter_add_sum_filter_not univ (fun x : α × β => x.1 ≠ g x.2)]
  ring

/-- **Fano's inequality.** For any estimator `g` of `X` from `Y` with error probability `Pₑ`,
`H(X|Y) ≤ h(Pₑ) + Pₑ log(|α| - 1)`. -/
theorem fano [DecidableEq α] (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (g : β → α)
    (hK : 2 ≤ Fintype.card α) :
    H p - H (snd p) ≤ binEntropy (err p g) + err p g * log (Fintype.card α - 1) := by
  set P := err p g with hP
  set K : ℝ := (Fintype.card α : ℝ) with hKdef
  have hK1 : (0 : ℝ) < K - 1 := by
    have : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hK
    linarith
  have hS := one_sub_err hp1 g
  rw [← hP] at hS
  have hP0 : 0 ≤ P := sum_nonneg fun x _ => hp0 x
  have hP1 : 0 ≤ 1 - P := hS ▸ sum_nonneg fun x _ => hp0 x
  let f : α × β → ℝ := fun x => if x.1 = g x.2 then 1 - P else P / (K - 1)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [f]
    split_ifs
    · exact hP1
    · exact div_nonneg hP0 hK1.le
  have hfsum : ∀ b, ∑ a, f (a, b) = 1 := by
    intro b
    have : ∀ a, f (a, b) = P / (K - 1) + if a = g b then 1 - P - P / (K - 1) else 0 := by
      intro a
      simp only [f]
      split_ifs <;> ring
    simp_rw [this]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [← hKdef]
    field_simp
    ring
  have hfpos : ∀ x, 0 < p x → 0 < f x := by
    intro x hx
    simp only [f]
    split_ifs with h
    · rw [hS]
      exact hx.trans_le (single_le_sum (fun y _ => hp0 y) (by simp [h]))
    · refine div_pos ?_ hK1
      exact hx.trans_le (single_le_sum (fun y _ => hp0 y) (by simp [h]))
  have key := gibbs (q := fun x => snd p x.2 * f x) hp0 hp1
    (fun x => mul_nonneg (snd_nonneg hp0 _) (hf0 x))
    (le_of_eq (by
      rw [Fintype.sum_prod_type, sum_comm]
      simp_rw [← mul_sum, hfsum, mul_one]
      rw [sum_snd, hp1]))
    (fun x hx => mul_pos (hx.trans_le (le_snd hp0 x.1 x.2)) (hfpos x hx))
  have hsum : ∑ x, p x * log (snd p x.2 * f x) =
      ∑ x, p x * log (snd p x.2) + ∑ x, p x * log (f x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (hp0 x).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [log_mul (h.trans_le (le_snd hp0 x.1 x.2)).ne' (hfpos x h).ne', mul_add]
  have hlogf : ∑ x, p x * log (f x) = (1 - P) * log (1 - P) + P * log (P / (K - 1)) := by
    have : ∀ x, p x * log (f x) =
        if x.1 ≠ g x.2 then p x * log (P / (K - 1)) else p x * log (1 - P) := by
      intro x
      simp only [f]
      split_ifs <;> first | rfl | contradiction
    simp_rw [this]
    have hPdef : ∑ x ∈ univ.filter (fun x : α × β => x.1 ≠ g x.2), p x = P := rfl
    rw [sum_ite, ← sum_mul, ← sum_mul, ← hS, hPdef]
    ring
  rw [hsum, sum_mul_snd p (fun b => log (snd p b)), hlogf] at key
  have hPlog : P * log (P / (K - 1)) = P * log P - P * log (K - 1) := by
    rcases hP0.eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [log_div h.ne' hK1.ne']
      ring
  rw [hPlog] at key
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, H_eq_sum_mul_neg_log (snd p),
    negMulLog, negMulLog]
  simp only [mul_neg, sum_neg_distrib] at key ⊢
  linarith

end Joint

end DiscreteEntropy
