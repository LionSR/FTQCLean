/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.EndpointInterpolation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rounding separated interpolation nodes

For an increasing positive grid with gaps at least
`(i-j)²/t`, rounding each point down by at most one increases
the negative mass of extrapolation at zero by a factor at most
`1/(1-4t)`, when `4t < 1`. The loss is independent of the number
of points. This applies in particular to Chebyshev extrema.
-/

open Finset

namespace Lagrange

variable {n : ℕ} {x y : Fin n → ℝ}

/-- Signs of extrapolation weights on a positive increasing grid. -/
theorem atZero_sign (hx : StrictMono x) (hp : ∀ i, 0 < x i) (i : Fin n) :
    atZero x i = (-1 : ℝ) ^ i.val * |atZero x i| := by
  have hh : ∏ j ∈ univ.erase i, (if j < i then (-1 : ℝ) else 1) = (-1) ^ i.val := by
    have hs : {j ∈ univ.erase i | j < i} = Iio i := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
      exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
    rw [prod_ite, hs, prod_const, Fin.card_Iio, prod_const_one, mul_one]
  rw [atZero, ← hh, abs_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
  · rw [ite_eq_left h, abs_of_neg (div_neg_of_pos_of_neg (hp j) (sub_neg.mpr (hx h))),
      neg_one_mul, neg_neg]
  · rw [ite_eq_right h.not_gt, abs_of_pos (div_pos (hp j) (sub_pos.mpr (hx h))), one_mul]

private theorem one_sub_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs (j : α) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    have h₀ := hf i (mem_insert_self i s)
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h₀.2))
    nlinarith [mul_nonneg h₀.1 (sum_nonneg (fun j hj => (hs j hj).1))]

private theorem sum_inv_sq (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 1), 1 / (j : ℝ) ^ 2 ≤ 2 := by
  let f (j : ℕ) := -2 / (j : ℝ)
  have hh (j : ℕ) (hj : j ∈ Ico 1 (n + 1)) :
      1 / (j : ℝ) ^ 2 ≤ f (j + 1) - f j := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hj'' : (0 : ℝ) < j := zero_lt_one.trans_le hj'
    unfold f
    push_cast
    field_simp
    linarith
  refine (sum_le_sum hh).trans ?_
  rw [sum_Ico_sub f (by omega)]
  have h : f (n + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  simpa [f] using h

private theorem sum_offsets (i : Fin n) :
    ∑ j ∈ univ.erase i, 1 / ((j.val : ℝ) - i.val) ^ 2 ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not _ (fun j => i < j)]
  refine (add_le_add (le_trans ?_ (sum_inv_sq n)) (le_trans ?_ (sum_inv_sq n))).trans
    (by norm_num)
  · refine sum_le_sum_of_injOn (fun j : Fin n => j.val - i.val) ?_ ?_ ?_
      (fun _ _ _ => by positivity)
    · intro j hj k hk h
      simp only [mem_coe, mem_filter, mem_erase, mem_univ, and_true, Fin.lt_def] at hj hk
      dsimp at h
      exact Fin.ext (by omega)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      have := (mem_filter.mp hj).2
      exact mem_Ico.mpr (by omega)
    · intro j hj
      rw [Nat.cast_sub (Fin.le_def.mp (mem_filter.mp hj).2.le)]
  · refine sum_le_sum_of_injOn (fun j : Fin n => i.val - j.val) ?_ ?_ ?_
      (fun _ _ _ => by positivity)
    · intro j hj k hk h
      simp only [mem_coe, mem_filter, mem_erase, mem_univ, and_true, Fin.lt_def] at hj hk
      dsimp at h
      exact Fin.ext (by omega)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hj
      exact mem_Ico.mpr (by omega)
    · intro j hj
      rw [Nat.cast_sub (Fin.le_def.mp (not_lt.mp (mem_filter.mp hj).2)), sub_sq_comm]

private theorem offset_pos {i j : Fin n} (h : i ≠ j) :
    1 ≤ ((i.val : ℝ) - j.val) ^ 2 := by
  have h₁ : (i.val : ℝ) + 1 ≤ j.val ∨ (j.val : ℝ) + 1 ≤ i.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val ∨ j.val + 1 ≤ i.val by omega)
  rcases h₁ with h₁ | h₁ <;> nlinarith

private theorem offset_product {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (i : Fin n) :
    1 - 4 * t ≤ ∏ j ∈ univ.erase i, (1 - t / ((j.val : ℝ) - i.val) ^ 2) := by
  let f (j : Fin n) := t / ((j.val : ℝ) - i.val) ^ 2
  have hf : ∑ j ∈ univ.erase i, f j ≤ 4 * t := by
    have he := mul_le_mul_of_nonneg_right (sum_offsets i) ht
    simpa only [sum_mul, one_div, inv_mul_eq_div, f] using he
  refine (sub_le_sub_left hf 1).trans (one_sub_sum _ f fun j hj => ?_)
  exact ⟨div_nonneg ht (sq_nonneg _), div_le_one_of_le₀
    (ht'.trans (offset_pos (mem_erase.mp hj).1)) (sq_nonneg _)⟩

private theorem factor_le {a b c d u t : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h₁ : c ≤ a) (h₂ : d ≤ b) (h₃ : a ≤ c + 1) (h₄ : b ≤ d + 1)
    (hu : 1 ≤ u) (hgap : u ≤ t * |a - b|)
    (hab : a ≠ b) (hcd : c ≠ d) :
    (1 - t / u) * |c / (c - d)| ≤ |a / (a - b)| := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hh : |a - b| ≤ |c - d| + 1 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (c - d), neg_le_abs (c - d)]
  have hh' : (1 - t / u) * |a - b| ≤ |c - d| := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    linarith [(one_le_div hp).mpr hgap]
  rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hc, ← mul_div_assoc,
    div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hcd)) (abs_pos.mpr (sub_ne_zero.mpr hab)),
    mul_comm _ c, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh' hc.le).trans (mul_le_mul_of_nonneg_right h₁
    (abs_nonneg _))

/-- Stability of extrapolation weights under monotone rounding,
assuming quadratic separation of the unrounded grid. -/
theorem mul_abs_atZero_le (hx : StrictMono x) (hy : StrictMono y) (hp : ∀ i, 0 < y i)
    (hle : ∀ i, y i ≤ x i) (hround : ∀ i, x i ≤ y i + 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hgap : ∀ i j, ((i.val : ℝ) - j.val) ^ 2 ≤ t * |x i - x j|) (i : Fin n) :
    (1 - 4 * t) * |atZero y i| ≤ |atZero x i| := by
  refine (mul_le_mul_of_nonneg_right (offset_product ht ht' i) (abs_nonneg _)).trans ?_
  rw [atZero, atZero, abs_prod, abs_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
  · refine mul_nonneg (sub_nonneg.mpr ?_) (abs_nonneg _)
    exact div_le_one_of_le₀ (ht'.trans (offset_pos (mem_erase.mp hj).1)) (sq_nonneg _)
  · have h := (mem_erase.mp hj).1
    exact factor_le ((hp j).trans_le (hle j)) (hp j) (hle j) (hle i) (hround j) (hround i)
      (offset_pos h) (hgap j i) (hx.injective.ne h) (hy.injective.ne h)

/-- The relative error is controlled on the excess above one, which
can be very small in applications. -/
theorem mul_endpointMass_sub_one_le [NeZero n]
    (hx : StrictMono x) (hy : StrictMono y) (hp : ∀ i, 0 < y i)
    (hle : ∀ i, y i ≤ x i) (hround : ∀ i, x i ≤ y i + 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hgap : ∀ i j, ((i.val : ℝ) - j.val) ^ 2 ≤ t * |x i - x j|) :
    (1 - 4 * t) * (endpointMass y - 1) ≤ endpointMass x - 1 := by
  rw [endpointMass_eq hy.injective, endpointMass_eq hx.injective, add_sub_cancel_left,
    add_sub_cancel_left, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm := mul_abs_atZero_le hx hy hp hle hround ht ht' hgap i
  conv_lhs => rw [atZero_sign hy hp i]
  conv_rhs => rw [atZero_sign hx (fun j => (hp j).trans_le (hle j)) i]
  rcases Nat.even_or_odd i.val with he | he
  · rw [he.neg_one_pow, one_mul, one_mul, max_eq_right (neg_nonpos.mpr (abs_nonneg _)),
      max_eq_right (neg_nonpos.mpr (abs_nonneg _)), mul_zero]
  · rw [he.neg_one_pow, neg_one_mul, neg_one_mul, neg_neg, neg_neg,
      max_eq_left (abs_nonneg _), max_eq_left (abs_nonneg _)]
    exact hm

end Lagrange
