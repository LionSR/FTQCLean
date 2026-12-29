/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The sharp count tail for local-stochastic noise

A set with at least `t` marks contains at least `t.choose j` marked
`j`-subsets. Double counting and the local-stochastic assumption bound
its probability by `n.choose j * q^j / t.choose j`. Optimizing in `j`
gives the exact worst-case probability, attained by a mixture of the
empty set and a uniform `t`-set. No independence hypothesis is needed.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {w : Finset X → ℝ}
  {q : ℝ} {j t n : ℕ}

/-- Count marks inside a designated subset by any factorial
moment. There is no condition on the marks outside it. -/
theorem count_inter_tail_mul (R : Finset X) (hw : IsLocalStochastic w (fun _ => q)) (t j : ℕ) :
    (t.choose j : ℝ) * ∑ S with t ≤ #(S ∩ R), w S ≤
      (#R).choose j * q ^ j := by
  have he (S : Finset X) :
      ∑ A ∈ R.powersetCard j, (if A ⊆ S then w S else 0) =
        ((#(S ∩ R)).choose j : ℝ) * w S := by
    have h : (R.powersetCard j).filter (fun A => A ⊆ S) = (S ∩ R).powersetCard j := by
      ext A
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul]
  calc
    _ ≤ ∑ S, ((#(S ∩ R)).choose j : ℝ) * w S := by
      rw [mul_sum]
      refine (sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose j (mem_filter.mp hS).2)) (hw.nonneg S)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun S _ _ => mul_nonneg (by positivity) (hw.nonneg S)
    _ = ∑ A ∈ R.powersetCard j, ∑ S with A ⊆ S, w S := by
      simp_rw [← he, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ R.powersetCard j, q ^ j := by
      refine sum_le_sum fun A hA => (hw.sum_superset_le A).trans_eq ?_
      rw [prod_const, (mem_powersetCard.mp hA).2]
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Factorial-moment bound on the number of marks. Taking `j = t`
recovers the ordinary union bound. Smaller orders can be much stronger. -/
theorem count_tail_mul (hw : IsLocalStochastic w (fun _ => q)) (t j : ℕ) :
    (t.choose j : ℝ) * ∑ S with t ≤ S.card, w S ≤
      (Fintype.card X).choose j * q ^ j := by
  simpa using count_inter_tail_mul (univ : Finset X) hw t j

namespace Count

/-- Upper bound obtained by counting `j`-subsets for event size `t`. -/
noncomputable def bound (n t j : ℕ) (q : ℝ) : ℝ :=
  n.choose j * q ^ j / t.choose j

theorem bound_nonneg (hq : 0 ≤ q) : 0 ≤ bound n t j q := by unfold bound; positivity

theorem tail_le (hw : IsLocalStochastic w (fun _ => q)) {t j : ℕ} (hj : j ≤ t) :
    ∑ S with t ≤ S.card, w S ≤ bound (Fintype.card X) t j q := by
  rw [bound, le_div_iff₀' (by exact_mod_cast Nat.choose_pos hj : (0 : ℝ) < t.choose j)]
  exact hw.count_tail_mul t j

/-- Put mass `a` on the uniform distribution on size-`t` sets and
the remaining mass on the empty set. -/
noncomputable def spike (t : ℕ) (a : ℝ) (S : Finset X) : ℝ :=
  (if S.card = t then a / (Fintype.card X).choose t else 0) +
    if S = ∅ then 1 - a else 0

omit [DecidableEq X] in
private theorem filter_card : univ.filter (fun S : Finset X => S.card = t) =
    univ.powersetCard t := by ext; simp [mem_powersetCard]

theorem spike_sum (ht : t ≤ Fintype.card X) (a : ℝ) :
    ∑ S : Finset X, spike t a S = 1 := by
  have hn : (0 : ℝ) < (Fintype.card X).choose t := by exact_mod_cast Nat.choose_pos ht
  unfold spike
  rw [sum_add_distrib, ← sum_filter, filter_card, sum_const, nsmul_eq_mul,
    card_powersetCard, card_univ, mul_div_cancel₀ _ hn.ne', sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

theorem spike_tail (ht : t ≤ Fintype.card X) (ht' : 1 ≤ t) (a : ℝ) :
    ∑ S : Finset X with t ≤ S.card, spike t a S = a := by
  have hn : (0 : ℝ) < (Fintype.card X).choose t := by exact_mod_cast Nat.choose_pos ht
  unfold spike
  rw [sum_add_distrib, sum_ite_eq', ite_eq_right (by simp; omega), add_zero, ← sum_filter,
    filter_filter]
  have he : (univ.filter fun S : Finset X => t ≤ S.card ∧ S.card = t) = univ.powersetCard t := by
    ext S
    simp [mem_powersetCard, and_iff_right_of_imp]
    omega
  rw [he, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, mul_div_cancel₀ _ hn.ne']

/-- Sharpness for any mass satisfying all subset moment constraints. -/
theorem spike_local (ht : t ≤ Fintype.card X) {a : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hc : ∀ i ≤ t, a ≤ bound (Fintype.card X) t i q) :
    IsLocalStochastic (spike (X := X) t a) (fun _ => q) := by
  have ha' : a ≤ 1 := by simpa [bound] using hc 0 (Nat.zero_le _)
  have hn : (0 : ℝ) < (Fintype.card X).choose t := by exact_mod_cast Nat.choose_pos ht
  refine ⟨fun S => ?_, spike_sum ht a, ?_⟩
  · unfold spike
    exact add_nonneg (by split <;> positivity) (by split <;> linarith)
  intro A
  rw [prod_const]
  by_cases hA : A = ∅
  · subst A
    simp [spike_sum ht]
  unfold spike
  rw [sum_add_distrib, sum_ite_eq', ite_eq_right (by simp [hA]), add_zero,
    ← sum_filter, filter_filter]
  have he : (univ.filter fun S : Finset X => A ⊆ S ∧ S.card = t) =
      (univ.powersetCard t).filter (fun S => A ⊆ S) := by
    ext S
    simp [mem_powersetCard, and_comm]
  rw [he, sum_const, nsmul_eq_mul]
  by_cases hk : A.card ≤ t
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hk, card_univ]
    have ha₀ : (0 : ℝ) < (Fintype.card X).choose A.card := by
      exact_mod_cast Nat.choose_pos (hk.trans ht)
    have ha₁ : (0 : ℝ) < t.choose A.card := by exact_mod_cast Nat.choose_pos hk
    have ha₂ := hc A.card hk
    rw [bound, le_div_iff₀ ha₁] at ha₂
    have hid : ((Fintype.card X).choose t : ℝ) * t.choose A.card =
        (Fintype.card X).choose A.card * ((Fintype.card X - A.card).choose (t - A.card) : ℝ) := by
      exact_mod_cast Nat.choose_mul hk
    rw [← mul_div_assoc, div_le_iff₀ hn]
    apply le_of_mul_le_mul_left _ ha₀
    rw [← mul_assoc, ← hid]
    linarith only [mul_le_mul_of_nonneg_right ha₂ hn.le]
  · have hh : (univ.powersetCard t).filter (fun S => A ⊆ S) = ∅ :=
      filter_eq_empty_iff.mpr fun S hs h => hk
        ((card_le_card h).trans_eq (mem_powersetCard.mp hs).2)
    rw [hh, card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- First factorial moment order after which the bounds no longer
decrease. At unit rate use order zero, as given by total division. -/
noncomputable def order (n t : ℕ) (q : ℝ) : ℕ :=
  ⌈((t : ℝ) - n * q) / (1 - q)⌉₊

theorem order_le (ht : t ≤ n) (hq : 0 ≤ q) (hq' : q ≤ 1) : order n t q ≤ t := by
  rcases hq'.eq_or_lt with rfl | h
  · simp [order]
  rw [order, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr h)]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t : ℝ) ≤ n) hq]

theorem order_le_iff (ht : t ≤ n) (hq' : q ≤ 1) :
    order n t q ≤ j ↔ (t : ℝ) - j ≤ q * (n - (j : ℝ)) := by
  rcases hq'.eq_or_lt with rfl | h
  · simp [order, ht]
  rw [order, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro he <;> linarith

private theorem choose_step {a : ℕ} (ha : j ≤ a) :
    (a.choose j : ℝ) * (a - (j : ℝ)) = a.choose (j+1) * ((j : ℝ) + 1) := by
  rw [← Nat.cast_sub ha]
  exact_mod_cast (Nat.choose_succ_right_eq a j).symm

theorem step (ht : t ≤ n) (hj : j < t) :
    bound n t (j+1) q * (t - (j : ℝ)) = bound n t j q * (q * (n - (j : ℝ))) := by
  have hp : (0 : ℝ) < t.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  have hp' : (0 : ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hj.le
  rw [bound, bound, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hp.ne' hp'.ne']
  calc
    _ = n.choose (j+1) * q ^ (j+1) * ((t.choose j : ℝ) * (t - (j : ℝ))) := by ring
    _ = q ^ j * q * t.choose (j+1) * ((n.choose (j+1) : ℝ) * ((j : ℝ) + 1)) := by
      rw [choose_step hj.le, pow_succ]
      ring
    _ = _ := by rw [← choose_step (hj.le.trans ht)]; ring

theorem minimum (ht : t ≤ n) (hq : 0 ≤ q) (hq' : q ≤ 1) (i : ℕ) (hi : i ≤ t) :
    bound n t (order n t q) q ≤ bound n t i q := by
  have hk := order_le ht hq hq'
  rcases le_total i (order n t q) with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have hjt : j < t := lt_of_lt_of_le hj hk
      have h₁ : (j : ℝ) < t := by exact_mod_cast hjt
      have h₂ := lt_of_not_ge (mt (order_le_iff (j := j) ht hq').mpr (not_le.mpr hj))
      refine ih.trans (le_of_mul_le_mul_right ?_ (sub_pos.mpr h₁))
      rw [step ht hjt]
      exact mul_le_mul_of_nonneg_left h₂.le (bound_nonneg hq)
  · induction h with
    | refl => exact le_rfl
    | @step j hj ih =>
      have h₁ : (j : ℝ) < t := by exact_mod_cast (show j < t from hi)
      have h₂ := (order_le_iff ht hq').mp hj
      refine (ih (by omega)).trans (le_of_mul_le_mul_right ?_ (sub_pos.mpr h₁))
      rw [step ht hi]
      exact mul_le_mul_of_nonneg_left h₂ (bound_nonneg hq)

/-- Maximum possible count tail at uniform local-stochastic rate `q`. -/
noncomputable def sharp (n t : ℕ) (q : ℝ) := bound n t (order n t q) q

theorem sharp_local (ht : t ≤ Fintype.card X) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsLocalStochastic (spike (X := X) t (sharp (Fintype.card X) t q)) (fun _ => q) :=
  spike_local ht (bound_nonneg hq) hq (minimum ht hq hq')

/-- **Exact worst-case count tail.** The bound holds for all correlations
allowed by local stochasticity. The uniform rare event shows equality. -/
theorem greatest_tail (ht : t ≤ Fintype.card X) (ht' : 1 ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsGreatest {a | ∃ w : Finset X → ℝ, IsLocalStochastic w (fun _ => q) ∧
      ∑ S with t ≤ S.card, w S = a} (sharp (Fintype.card X) t q) := by
  refine ⟨⟨_, sharp_local ht hq hq', spike_tail ht ht' _⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact tail_le hw (order_le ht hq hq')

/-- If the mean budget covers `t`, a uniform `t`-set has the required
local-stochastic law. -/
theorem uniform (ht : t ≤ Fintype.card X) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hb : (t : ℝ) ≤ Fintype.card X * q) :
    IsLocalStochastic (spike (X := X) t 1) (fun _ => q) := by
  have hz : order (Fintype.card X) t q = 0 :=
    Nat.eq_zero_of_le_zero ((order_le_iff ht hq').mpr (by simpa [mul_comm] using hb))
  simpa [sharp, hz, bound] using sharp_local ht hq hq'

end Count
end IsLocalStochastic
