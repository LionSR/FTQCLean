/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Move-to-front is 2-competitive against static lists (Sleator–Tarjan)

In the **list update problem** the items of a finite set `α` are kept in a linear list;
accessing an item costs its position (`1` for the front). The **move-to-front** heuristic
(MTF) moves each accessed item to the front, keeping the relative order of the others.

We describe the MTF list by its precedence relation `before σ r0 t y x` ("`y` is ahead of `x`
before the `t`-th access"): initially the order given by the ranking `r0`, and after accessing
`σ t` that item is ahead of everything while other pairs keep their order. The access cost is
`1 +` the number of items ahead.

* `MoveToFront.before_total`, `MoveToFront.before_asymm`: the relation is a strict total order
  at every time, i.e. it is a list order.
* `MoveToFront.amortized`: with the potential `Φ` = number of inversions between the MTF list and
  a fixed list `r`, each access costs MTF at most `2 c - 1 - ΔΦ`, where `c` is the cost of the
  access in the fixed list.
* `MoveToFront.mtf_competitive`: `cost_MTF(σ) + |σ| ≤ 2 cost_r(σ) + Φ₀`, and
  `MoveToFront.mtf_two_competitive`: if MTF starts in the order `r`,
  `cost_MTF(σ) ≤ 2 cost_r(σ) - |σ|` for every request sequence `σ`.

## References

* D. D. Sleator, R. E. Tarjan, *Amortized efficiency of list update and paging rules*, CACM 28
  (1985).
-/

namespace MoveToFront

open Finset

variable {α : Type*} [DecidableEq α] (σ : ℕ → α) (r0 r : α → ℕ)

/-- `before σ r0 t y x`: in the MTF list before the `t`-th access, `y` is ahead of `x`. -/
def before : ℕ → α → α → Bool
  | 0, y, x => decide (r0 y < r0 x)
  | t + 1, y, x => decide (y ≠ x) && (decide (y = σ t) || (decide (x ≠ σ t) && before t y x))

@[simp] lemma before_zero (y x : α) : before σ r0 0 y x = true ↔ r0 y < r0 x := by
  simp [before]

@[simp] lemma before_succ (t : ℕ) (y x : α) :
    before σ r0 (t + 1) y x = true ↔ y ≠ x ∧ (y = σ t ∨ (x ≠ σ t ∧ before σ r0 t y x = true)) :=
  by simp [before]

lemma ne_of_before {t : ℕ} {y x : α} (h : before σ r0 t y x = true) : y ≠ x := by
  cases t with
  | zero => rintro rfl; simp at h
  | succ t => exact ((before_succ σ r0 t y x).mp h).1

/-- The MTF precedence is asymmetric. -/
lemma before_asymm (t : ℕ) (y x : α) (h : before σ r0 t y x = true) :
    before σ r0 t x y = false := by
  induction t with
  | zero => simp only [before_zero] at h; simp [before]; omega
  | succ t ih =>
    rw [before_succ] at h
    rw [← Bool.not_eq_true, before_succ]
    rintro ⟨hxy, hx | ⟨hy, hb⟩⟩
    · rcases h with ⟨hne, hy | ⟨hx', _⟩⟩
      · exact hne (hy.trans hx.symm)
      · exact hx' hx
    · rcases h with ⟨_, hy' | ⟨_, hb'⟩⟩
      · exact hy hy'
      · rw [ih hb'] at hb; exact Bool.false_ne_true hb

/-- The MTF precedence is total on distinct items (when the initial ranking is injective). -/
lemma before_total (hr0 : Function.Injective r0) (t : ℕ) {y x : α} (hyx : y ≠ x) :
    before σ r0 t y x = true ∨ before σ r0 t x y = true := by
  induction t with
  | zero =>
    simp only [before_zero]
    rcases lt_trichotomy (r0 y) (r0 x) with h | h | h
    · exact Or.inl h
    · exact absurd (hr0 h) hyx
    · exact Or.inr h
  | succ t ih =>
    simp only [before_succ]
    by_cases hy : y = σ t
    · exact Or.inl ⟨hyx, Or.inl hy⟩
    by_cases hx : x = σ t
    · exact Or.inr ⟨hyx.symm, Or.inl hx⟩
    rcases ih with h | h
    · exact Or.inl ⟨hyx, Or.inr ⟨hx, h⟩⟩
    · exact Or.inr ⟨hyx.symm, Or.inr ⟨hy, h⟩⟩

variable [Fintype α]

/-- Cost of the `t`-th access for MTF. -/
def mtfCost (t : ℕ) : ℕ := 1 + (univ.filter fun y => before σ r0 t y (σ t) = true).card

/-- Cost of the `t`-th access in the static list ranked by `r`. -/
def staticCost (t : ℕ) : ℕ := 1 + (univ.filter fun y => r y < r (σ t)).card

/-- The potential: inversions between the MTF list and the static list. -/
def Φ (t : ℕ) : ℕ := ∑ y, ∑ z, if before σ r0 t y z = true ∧ r z < r y then 1 else 0

omit [Fintype α] in
lemma key (t : ℕ) (y z : α) :
    (if before σ r0 (t + 1) y z = true ∧ r z < r y then 1 else 0) +
      (if z = σ t ∧ (before σ r0 t y (σ t) = true ∧ r (σ t) < r y) then 1 else 0) ≤
    (if before σ r0 t y z = true ∧ r z < r y then 1 else 0) +
      (if y = σ t ∧ r z < r (σ t) then 1 else 0) := by
  by_cases hy : y = σ t
  · subst hy
    split_ifs <;> simp_all
  · by_cases hz : z = σ t
    · subst hz
      split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- **Amortized cost of one access.** -/
theorem amortized (hr : Function.Injective r) (t : ℕ) :
    mtfCost σ r0 t + Φ σ r0 r (t + 1) + 1 ≤ 2 * staticCost σ r t + Φ σ r0 r t := by
  set x := σ t with hx
  have h := sum_le_sum fun y (_ : y ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => key σ r0 r t y z
  simp only [sum_add_distrib] at h
  have e1 : ∑ y : α, ∑ z : α,
      (if z = x ∧ (before σ r0 t y x = true ∧ r x < r y) then 1 else 0) =
      (univ.filter fun y => before σ r0 t y x = true ∧ r x < r y).card := by
    rw [card_filter]
    refine sum_congr rfl fun y _ => ?_
    simp [ite_and]
  have e2 : ∑ y : α, ∑ z : α, (if y = x ∧ r z < r x then 1 else 0) =
      (univ.filter fun z => r z < r x).card := by
    rw [card_filter, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp [ite_and]
  rw [e1, e2] at h
  have hP : (univ.filter fun y => before σ r0 t y x = true).card ≤
      (univ.filter fun y => before σ r0 t y x = true ∧ r x < r y).card +
        (univ.filter fun z => r z < r x).card := by
    refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
    rcases lt_or_ge (r y) (r x) with h' | h'
    · exact Or.inr h'
    · refine Or.inl ⟨hy, lt_of_le_of_ne h' fun he => ne_of_before σ r0 hy (hr he).symm⟩
  unfold mtfCost staticCost Φ at *
  rw [← hx] at *
  omega

/-- **Move-to-front is 2-competitive** against every static list, up to the initial potential:
`cost_MTF + m ≤ 2 cost_static + Φ₀` over the first `m` requests. -/
theorem mtf_competitive (hr : Function.Injective r) (m : ℕ) :
    ∑ t ∈ range m, mtfCost σ r0 t + m ≤ 2 * ∑ t ∈ range m, staticCost σ r t + Φ σ r0 r 0 := by
  have : ∀ m, ∑ t ∈ range m, mtfCost σ r0 t + Φ σ r0 r m + m ≤
      2 * ∑ t ∈ range m, staticCost σ r t + Φ σ r0 r 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      have := amortized σ r0 r hr m
      omega
  have := this m
  omega

/-- The initial potential is at most `|α|²`. -/
lemma Φ_zero_le : Φ σ r0 r 0 ≤ Fintype.card α ^ 2 := by
  unfold Φ
  calc ∑ y : α, ∑ z : α, (if before σ r0 0 y z = true ∧ r z < r y then 1 else 0)
      ≤ ∑ _y : α, ∑ _z : α, 1 := sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = Fintype.card α ^ 2 := by simp [sq]

/-- **Sleator–Tarjan.** If MTF starts with the list ordered by `r`, then for every request
sequence, `cost_MTF ≤ 2 cost_r - m` over the first `m` requests. -/
theorem mtf_two_competitive (hr : Function.Injective r) (m : ℕ) :
    ∑ t ∈ range m, mtfCost σ r t + m ≤ 2 * ∑ t ∈ range m, staticCost σ r t := by
  have h0 : Φ σ r r 0 = 0 := by
    unfold Φ
    refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    simp only [before_zero]
    split_ifs with h <;> omega
  simpa [h0] using mtf_competitive σ r r hr m

end MoveToFront
