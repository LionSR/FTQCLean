/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Next Fit bin packing

Items of sizes `s ∈ (0, 1]` arrive in a list and are packed into unit bins by **Next Fit**: keep
one open bin; put the item there if it fits, otherwise close the bin and open a new one.

* `BinPacking.nextFit_le`: Next Fit uses at most `2 S + 1` bins, `S` the total size (two
  consecutive bins always hold more than `1`).
* `BinPacking.card_ge_total`: any packing into unit bins uses at least `S` bins.
* `BinPacking.nextFit_le_opt`: hence Next Fit uses at most `2 OPT + 1` bins.

## References

* D. S. Johnson, *Fast algorithms for bin packing*, J. Comput. Syst. Sci. 8 (1974).
-/

open Finset

namespace BinPacking

/-- Next Fit state: number of bins opened and load of the open bin. -/
noncomputable def step (st : ℕ × ℝ) (s : ℝ) : ℕ × ℝ :=
  if st.2 + s ≤ 1 then (st.1, st.2 + s) else (st.1 + 1, s)

/-- Next Fit on a list of sizes, starting from one empty bin. -/
noncomputable def nextFit (l : List ℝ) : ℕ × ℝ := l.foldl step (1, 0)

/-- The invariant `2 · (total so far) ≥ (bins - 1) + load`, with `0 ≤ load ≤ 1`. -/
theorem inv (l : List ℝ) (hl : ∀ s ∈ l, 0 < s ∧ s ≤ 1) :
    ((nextFit l).1 : ℝ) - 1 + (nextFit l).2 ≤ 2 * l.sum ∧ 0 ≤ (nextFit l).2 ∧
      (nextFit l).2 ≤ 1 ∧ 1 ≤ (nextFit l).1 := by
  induction l using List.reverseRecOn with
  | nil => simp [nextFit]
  | append_singleton l s ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun t ht => hl t (List.mem_append_left _ ht)
    obtain ⟨hs0, hs1⟩ := hl s (by simp)
    rw [nextFit, List.foldl_append, List.foldl_cons, List.foldl_nil, ← nextFit,
      List.sum_append, List.sum_singleton]
    unfold step
    split_ifs with h
    · exact ⟨by simp only; linarith, by simp only; linarith, h, h4⟩
    · refine ⟨?_, hs0.le, hs1, by simp only; omega⟩
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [not_le.mp h]

/-- **Next Fit uses at most `2 S + 1` bins.** -/
theorem nextFit_le (l : List ℝ) (hl : ∀ s ∈ l, 0 < s ∧ s ≤ 1) :
    ((nextFit l).1 : ℝ) ≤ 2 * l.sum + 1 := by
  obtain ⟨h1, h2, -, -⟩ := inv l hl
  linarith

/-- **Lower bound.** If the items `Fin n` (sizes `s`) are packed by `b : Fin n → Fin m` with
every bin's load at most `1`, then `m ≥ ∑ s`. -/
theorem card_ge_total {n m : ℕ} (s : Fin n → ℝ) (b : Fin n → Fin m)
    (hload : ∀ j, ∑ i ∈ univ.filter (b · = j), s i ≤ 1) : ∑ i, s i ≤ m := by
  rw [← sum_fiberwise univ b s]
  calc ∑ j, ∑ i ∈ univ.filter (b · = j), s i ≤ ∑ _j : Fin m, (1 : ℝ) :=
        sum_le_sum fun j _ => hload j
    _ = m := by simp

/-- **Next Fit is within `2 OPT + 1`.** -/
theorem nextFit_le_opt {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i ∧ s i ≤ 1)
    (b : Fin n → Fin m) (hload : ∀ j, ∑ i ∈ univ.filter (b · = j), s i ≤ 1) :
    ((nextFit (List.ofFn s)).1 : ℝ) ≤ 2 * m + 1 := by
  have h1 := nextFit_le (List.ofFn s) (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    exact hs i)
  have h2 := card_ge_total s b hload
  rw [List.sum_ofFn] at h1
  linarith

end BinPacking
