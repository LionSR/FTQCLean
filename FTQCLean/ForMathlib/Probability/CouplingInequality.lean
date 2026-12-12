/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The coupling inequality and the maximal coupling

For distributions `p, q` on a finite set, a *coupling* is a joint law `π` with marginals `p`
and `q`.

* `tv_le_off` (**coupling inequality**): `d_TV(p, q) ≤ P_π(X ≠ Y)` for every coupling `π`.
* `isCoupling_maxCoupling`, `off_maxCoupling`: the **maximal coupling**, with diagonal
  `min(p, q)` and off-diagonal part `(p - min)(q - min) / d_TV`, is a coupling attaining
  equality.
* `tv_eq_min`: so `d_TV(p, q) = min_π P_π(X ≠ Y)`.

This is the basic tool behind coupling proofs of mixing (Doeblin, path coupling).

## References

* T. Lindvall, *Lectures on the Coupling Method*, Wiley (1992), §I.2.
* D. Levin, Y. Peres, E. Wilmer, *Markov Chains and Mixing Times*, Prop. 4.7.
-/

open Finset

namespace CouplingInequality

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total variation distance. -/
noncomputable def tv (p q : α → ℝ) : ℝ := (1 / 2) * ∑ x, |p x - q x|

/-- `π` is a coupling of `p` and `q`. -/
structure IsCoupling (p q : α → ℝ) (π : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ π x y
  fst : ∀ x, ∑ y, π x y = p x
  snd : ∀ y, ∑ x, π x y = q y

/-- Mass off the diagonal, i.e. `P(X ≠ Y)`. -/
noncomputable def off (π : α → α → ℝ) : ℝ := ∑ x, ∑ y, if x = y then 0 else π x y

theorem off_eq (π : α → α → ℝ) : off π = ∑ x, ∑ y, π x y - ∑ x, π x x := by
  unfold off
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x)]
  simp only [ite_true]
  rw [sum_congr rfl fun y hy => ite_eq_right (Ne.symm (ne_of_mem_erase hy))]
  ring

theorem abs_sub_le (π : α → α → ℝ) (hπ : ∀ x y, 0 ≤ π x y) (x : α) :
    |∑ y, π x y - ∑ y, π y x| ≤
      (∑ y, if x = y then 0 else π x y) + ∑ y, if y = x then 0 else π y x := by
  have h1 : ∑ y, π x y - ∑ y, π y x =
      (∑ y, if x = y then 0 else π x y) - ∑ y, if y = x then 0 else π y x := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ (fun y => π y x) (mem_univ x),
      ← add_sum_erase _ (fun y => if x = y then 0 else π x y) (mem_univ x),
      ← add_sum_erase _ (fun y => if y = x then 0 else π y x) (mem_univ x)]
    simp only [ite_true, zero_add]
    rw [sum_congr rfl fun y hy => ite_eq_right (Ne.symm (ne_of_mem_erase hy)),
      sum_congr rfl fun y (hy : y ∈ univ.erase x) => ite_eq_right (ne_of_mem_erase hy)]
    ring
  have h0 : ∀ a b, 0 ≤ (if a = b then 0 else π a b) := fun a b => by
    split_ifs
    · exact le_rfl
    · exact hπ a b
  rw [h1]
  refine (abs_sub _ _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (sum_nonneg fun y _ => h0 x y), abs_of_nonneg (sum_nonneg fun y _ => h0 y x)]

/-- **The coupling inequality**: `d_TV(p, q) ≤ P(X ≠ Y)` for every coupling. -/
theorem tv_le_off {p q : α → ℝ} {π : α → α → ℝ} (h : IsCoupling p q π) : tv p q ≤ off π := by
  unfold tv
  have : ∑ x, |p x - q x| ≤ 2 * off π := by
    calc ∑ x, |p x - q x| = ∑ x, |∑ y, π x y - ∑ y, π y x| := by
          refine sum_congr rfl fun x _ => ?_; rw [h.fst, h.snd]
      _ ≤ ∑ x, ((∑ y, if x = y then 0 else π x y) + ∑ y, if y = x then 0 else π y x) :=
          sum_le_sum fun x _ => abs_sub_le π h.nonneg x
      _ = 2 * off π := by
          rw [sum_add_distrib, sum_comm (f := fun x y => if y = x then 0 else π y x)]
          unfold off; ring
  linarith


section Maximal

variable {p q : α → ℝ}

theorem two_mul_sub_min (a b : ℝ) : 2 * (a - min a b) = (a - b) + |a - b| := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring

omit [DecidableEq α] in
theorem sum_sub_min (hpq : ∑ x, p x = ∑ x, q x) : ∑ x, (p x - min (p x) (q x)) = tv p q := by
  have : ∑ x, 2 * (p x - min (p x) (q x)) = ∑ x, ((p x - q x) + |p x - q x|) :=
    sum_congr rfl fun x _ => two_mul_sub_min _ _
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib (f := p) (g := q), hpq, sub_self,
    zero_add] at this
  unfold tv; linarith

omit [DecidableEq α] in
theorem sum_sub_min' (hpq : ∑ x, p x = ∑ x, q x) : ∑ x, (q x - min (p x) (q x)) = tv p q := by
  have := sum_sub_min (p := q) (q := p) hpq.symm
  have htv : tv q p = tv p q := by
    unfold tv; congr 1; exact sum_congr rfl fun x _ => abs_sub_comm _ _
  simpa only [min_comm, htv] using this

/-- The **maximal coupling**: diagonal `min(p, q)`, off-diagonal the normalised product of the
excesses. -/
noncomputable def maxCoupling (p q : α → ℝ) (x y : α) : ℝ :=
  (if x = y then min (p x) (q x) else 0) +
    (p x - min (p x) (q x)) * (q y - min (p y) (q y)) / tv p q

omit [DecidableEq α] in
theorem excess_mul_div (hpq : ∑ x, p x = ∑ x, q x) (x : α) :
    (p x - min (p x) (q x)) * tv p q / tv p q = p x - min (p x) (q x) := by
  by_cases h0 : tv p q = 0
  · have hz := (sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (min_le_left (p y) (q y))).1
      ((sum_sub_min hpq).trans h0) x (mem_univ x)
    rw [hz]; simp
  · exact mul_div_cancel_right₀ _ h0

omit [DecidableEq α] in
theorem excess_mul_div' (hpq : ∑ x, p x = ∑ x, q x) (y : α) :
    tv p q * (q y - min (p y) (q y)) / tv p q = q y - min (p y) (q y) := by
  by_cases h0 : tv p q = 0
  · have hz := (sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (min_le_right (p y) (q y))).1
      ((sum_sub_min' hpq).trans h0) y (mem_univ y)
    rw [hz]; simp
  · exact mul_div_cancel_left₀ _ h0

omit [DecidableEq α] in
theorem tv_nonneg : 0 ≤ tv p q := by
  unfold tv; have := sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (p x - q x); positivity

omit [Fintype α] [DecidableEq α] in
theorem excess_mul_excess (x : α) :
    (p x - min (p x) (q x)) * (q x - min (p x) (q x)) = 0 := by
  rcases le_total (p x) (q x) with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

theorem isCoupling_maxCoupling (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpq : ∑ x, p x = ∑ x, q x) : IsCoupling p q (maxCoupling p q) where
  nonneg x y := by
    unfold maxCoupling
    have h1 : 0 ≤ (if x = y then min (p x) (q x) else 0) := by
      split_ifs
      · exact le_min (hp x) (hq x)
      · exact le_rfl
    have h2 := sub_nonneg.2 (min_le_left (p x) (q x))
    have h3 := sub_nonneg.2 (min_le_right (p y) (q y))
    have := tv_nonneg (p := p) (q := q)
    positivity
  fst x := by
    unfold maxCoupling
    rw [sum_add_distrib]
    simp only [sum_ite_eq, mem_univ, ite_true]
    simp only [mul_div_assoc]
    rw [← mul_sum, ← sum_div, sum_sub_min' hpq, ← mul_div_assoc, excess_mul_div hpq]
    ring
  snd y := by
    unfold maxCoupling
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true]
    simp only [div_eq_mul_inv, mul_comm _ (q y - _), mul_assoc]
    rw [← mul_sum, ← sum_mul, sum_sub_min hpq, ← div_eq_mul_inv, ← mul_div_assoc,
      mul_comm (q y - _) (tv p q), excess_mul_div' hpq]
    ring

/-- The maximal coupling attains the coupling inequality: `P(X ≠ Y) = d_TV(p, q)`. -/
theorem off_maxCoupling (hpq : ∑ x, p x = ∑ x, q x) : off (maxCoupling p q) = tv p q := by
  rw [off_eq]
  have hd : ∀ x, maxCoupling p q x x = min (p x) (q x) := fun x => by
    unfold maxCoupling; rw [excess_mul_excess]; simp
  simp only [hd]
  unfold maxCoupling
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mul_div_assoc, ← mul_sum, ← sum_div,
    sum_sub_min' hpq]
  rw [← sum_mul, sum_sub_min hpq]
  by_cases h0 : tv p q = 0
  · rw [h0]; simp
  · rw [div_self h0]; ring

/-- **The coupling characterisation of total variation**: `d_TV(p, q)` is the minimum of
`P(X ≠ Y)` over couplings, attained by `maxCoupling`. -/
theorem tv_eq_min (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hpq : ∑ x, p x = ∑ x, q x) :
    (∀ π, IsCoupling p q π → tv p q ≤ off π) ∧ IsCoupling p q (maxCoupling p q) ∧
      off (maxCoupling p q) = tv p q :=
  ⟨fun _ h => tv_le_off h, isCoupling_maxCoupling hp hq hpq, off_maxCoupling hpq⟩

end Maximal

end CouplingInequality
