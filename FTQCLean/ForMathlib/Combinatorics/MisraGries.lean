/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Misra–Gries frequent items summary

A stream `l : List α` is read once while keeping at most `k` nonzero counters `c : α → ℕ`. On
arrival of `x`: if `x` has a counter, or fewer than `k` counters are in use, increment `c x`;
otherwise decrement every nonzero counter (and drop `x`).

`MisraGries.estimate`: after reading a stream of length `m`, at most `k` counters are nonzero
and **every estimate is within `m / (k + 1)` of the true frequency**:
`c y ≤ count y l` and `(k + 1) count y l ≤ (k + 1) c y + m`.

`MisraGries.heavy_hitter`: consequently every item occurring more than `m / (k + 1)` times keeps
a nonzero counter.

**Proof.** Track the number `D` of decrement rounds. Each such round removes `k + 1` units from
the total (one from each of the `k` counters plus the dropped arrival), so
`∑ c + (k + 1) D = m`; and each occurrence of `y` is counted unless it is lost in one of the `D`
decrement rounds: `count y ≤ c y + D` (`MisraGries.inv_run`).

## References

* J. Misra and D. Gries, *Finding repeated elements*, Sci. Comput. Program. 2 (1982).
-/

open Finset

namespace MisraGries

variable {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)

/-- Items with a nonzero counter. -/
def supp (c : α → ℕ) : Finset α := univ.filter fun y => c y ≠ 0

/-- One step, also counting decrement rounds. -/
def step (s : (α → ℕ) × ℕ) (x : α) : (α → ℕ) × ℕ :=
  if s.1 x ≠ 0 ∨ #(supp s.1) < k then (Function.update s.1 x (s.1 x + 1), s.2)
  else (fun y => s.1 y - 1, s.2 + 1)

/-- The summary after reading the stream, with the number of decrement rounds. -/
def run (l : List α) : (α → ℕ) × ℕ := l.foldl (step k) (0, 0)

/-- The invariant. -/
structure Inv (l : List α) (s : (α → ℕ) × ℕ) : Prop where
  card_le : #(supp s.1) ≤ k
  total : ∑ y, s.1 y + (k + 1) * s.2 = l.length
  le_count : ∀ y, s.1 y ≤ l.count y
  count_le : ∀ y, l.count y ≤ s.1 y + s.2

omit [Fintype α] in
lemma count_append_singleton (l : List α) (x y : α) :
    (l ++ [x]).count y = l.count y + if x = y then 1 else 0 := by
  simp [List.count_append, List.count_singleton]

lemma inv_step {l : List α} {c : α → ℕ} {D : ℕ} (h : Inv k l (c, D)) (x : α) :
    Inv k (l ++ [x]) (step k (c, D) x) := by
  have hk : #(supp c) ≤ k := h.card_le
  have ht : ∑ y, c y + (k + 1) * D = l.length := h.total
  have hl : ∀ y, c y ≤ l.count y := h.le_count
  have hu : ∀ y, l.count y ≤ c y + D := h.count_le
  unfold step
  dsimp only
  split_ifs with hc
  · -- increment
    have hsupp : supp (Function.update c x (c x + 1)) ⊆ insert x (supp c) := by
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have := (mem_filter.1 hy).2
        rwa [Function.update_of_ne hyx] at this
    refine ⟨?_, ?_, fun y => ?_, fun y => ?_⟩
    · refine (card_le_card hsupp).trans ?_
      rcases hc with hc | hc
      · rw [insert_eq_of_mem (show x ∈ supp c from mem_filter.2 ⟨mem_univ _, hc⟩)]; exact hk
      · exact (card_insert_le _ _).trans hc
    · change ∑ y, Function.update c x (c x + 1) y + (k + 1) * D = (l ++ [x]).length
      simp only [List.length_append, List.length_singleton]
      rw [sum_update_of_mem (mem_univ x), ← ht, ← add_sum_erase _ _ (mem_univ x)]
      simp only [sdiff_singleton_eq_erase]
      omega
    · change Function.update c x (c x + 1) y ≤ (l ++ [x]).count y
      rw [count_append_singleton]
      by_cases hyx : x = y
      · subst hyx; simp only [Function.update_self, ite_true]; have := hl x; omega
      · simp only [Function.update_of_ne (Ne.symm hyx), hyx, ite_false]; exact hl y
    · change (l ++ [x]).count y ≤ Function.update c x (c x + 1) y + D
      rw [count_append_singleton]
      by_cases hyx : x = y
      · subst hyx; simp only [Function.update_self, ite_true]; have := hu x; omega
      · simp only [Function.update_of_ne (Ne.symm hyx), hyx, ite_false]; exact hu y
  · -- decrement round
    simp only [not_or, not_not, not_lt] at hc
    obtain ⟨hcx, hk'⟩ := hc
    have hcard : #(supp c) = k := le_antisymm hk hk'
    refine ⟨?_, ?_, fun y => ?_, fun y => ?_⟩
    · change #(supp fun y => c y - 1) ≤ k
      refine (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩).trans hk
      have : c y - 1 ≠ 0 := (mem_filter.1 hy).2
      omega
    · change ∑ y, (c y - 1) + (k + 1) * (D + 1) = (l ++ [x]).length
      have hsum : ∑ y, (c y - 1) + #(supp c) = ∑ y, c y := by
        rw [supp, card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs with hy <;> omega
      simp only [List.length_append, List.length_singleton]
      rw [← ht, ← hsum, hcard]
      ring
    · change c y - 1 ≤ (l ++ [x]).count y
      rw [count_append_singleton]
      have := hl y
      omega
    · change (l ++ [x]).count y ≤ c y - 1 + (D + 1)
      rw [count_append_singleton]
      have := hu y
      by_cases hyx : x = y
      · subst hyx; rw [hcx] at this ⊢; simp only [ite_true]; omega
      · simp only [hyx, ite_false]; omega

lemma inv_run (l : List α) : Inv k l (run k l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [supp, run], by simp [run], by simp [run], by simp [run]⟩
  | append_singleton l x ih =>
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step k ih x

/-- **Misra–Gries.** After reading `l` at most `k` counters are in use, and each counter
underestimates the frequency of its item by at most `|l| / (k + 1)`. -/
theorem estimate (l : List α) :
    #(supp (run k l).1) ≤ k ∧ ∀ y, (run k l).1 y ≤ l.count y ∧
      (k + 1) * l.count y ≤ (k + 1) * (run k l).1 y + l.length := by
  have h := inv_run k l
  refine ⟨h.card_le, fun y => ⟨h.le_count y, ?_⟩⟩
  have h1 := h.count_le y
  have h2 := h.total
  have : (k + 1) * l.count y ≤ (k + 1) * ((run k l).1 y + (run k l).2) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

/-- **Heavy hitters.** Every item occurring more than `|l| / (k + 1)` times keeps a counter. -/
theorem heavy_hitter (l : List α) {y : α} (hy : l.length < (k + 1) * l.count y) :
    y ∈ supp (run k l).1 := by
  refine mem_filter.2 ⟨mem_univ _, fun h0 => ?_⟩
  have := ((estimate k l).2 y).2
  rw [h0] at this
  omega

end MisraGries
