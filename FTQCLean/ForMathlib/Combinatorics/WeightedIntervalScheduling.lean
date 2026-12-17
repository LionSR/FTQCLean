/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Weighted interval scheduling by dynamic programming

Jobs `0, 1, 2, …` occupy intervals `[s i, f i)` and carry weights `w i`.  They are sorted by
finish time (`f` monotone).  A set of jobs is *compatible* if, for `i < j` in the set, job `i`
finishes before job `j` starts.  The greedy rule is optimal only for unit weights (see
`IntervalScheduling`); with weights one uses the dynamic program

`OPT(j + 1) = max (OPT j) (w j + OPT (p j))`,

where `OPT j` is the best weight of a compatible subset of the first `j` jobs, and `p j` is the
number of jobs `i < j` with `f i ≤ s j`.  These form a prefix of `0, …, j - 1` because `f` is
monotone.

## Main results

* `exists_pred`: the predecessor index `p j` exists (it can be found by binary search).
* `opt_zero`, `opt_succ`: the Bellman recurrence, giving an `O(n log n)` algorithm.
* `opt_mono`: `OPT` is monotone.
-/

open Finset

namespace WeightedIntervalScheduling

variable (s f w : ℕ → ℝ)

/-- Compatibility for jobs sorted by finish time. -/
def Comp (S : Finset ℕ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i < j → f i ≤ s j

open Classical in
/-- Compatible subsets of the first `j` jobs. -/
noncomputable def feasible (j : ℕ) : Finset (Finset ℕ) := (range j).powerset.filter (Comp s f)

lemma empty_mem_feasible (j : ℕ) : ∅ ∈ feasible s f j := by
  simp [feasible, Comp]

lemma mem_feasible {j : ℕ} {S : Finset ℕ} : S ∈ feasible s f j ↔ S ⊆ range j ∧ Comp s f S := by
  simp [feasible]

/-- Optimal weight of a compatible subset of the first `j` jobs. -/
noncomputable def opt (j : ℕ) : ℝ :=
  (feasible s f j).sup' ⟨∅, empty_mem_feasible s f j⟩ (fun S => ∑ i ∈ S, w i)

/-- The predecessor index: `p ≤ j` and, for `i < j`, `f i ≤ s j ↔ i < p`. -/
def IsPred (j p : ℕ) : Prop := p ≤ j ∧ ∀ i < j, (f i ≤ s j ↔ i < p)

/-- The predecessor index exists when `f` is monotone. -/
theorem exists_pred (hf : Monotone f) (j : ℕ) : ∃ p, IsPred s f j p := by
  classical
  have hex : ∃ k, k = j ∨ s j < f k := ⟨j, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun i hi => ⟨fun hfi => ?_, fun hip => ?_⟩⟩
  · by_contra hge
    push Not at hge
    rcases Nat.find_spec hex with h | h
    · omega
    · linarith [hf hge]
  · have := Nat.find_min hex hip
    push Not at this
    exact this.2

lemma le_opt {j : ℕ} {S : Finset ℕ} (hS : S ∈ feasible s f j) : ∑ i ∈ S, w i ≤ opt s f w j :=
  le_sup' (fun S => ∑ i ∈ S, w i) hS

lemma exists_opt (j : ℕ) : ∃ S ∈ feasible s f j, ∑ i ∈ S, w i = opt s f w j := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' ⟨∅, empty_mem_feasible s f j⟩
    (fun S => ∑ i ∈ S, w i)
  exact ⟨S, hS, h.symm⟩

theorem opt_zero : opt s f w 0 = 0 := by
  obtain ⟨S, hS, h⟩ := exists_opt s f w 0
  rw [mem_feasible, range_zero, subset_empty] at hS
  rw [← h, hS.1, sum_empty]

theorem opt_le_succ (j : ℕ) : opt s f w j ≤ opt s f w (j + 1) := by
  obtain ⟨S, hS, h⟩ := exists_opt s f w j
  rw [← h]
  rw [mem_feasible] at hS
  exact le_opt s f w ((mem_feasible s f).2
    ⟨hS.1.trans (range_subset_range.2 (Nat.le_succ j)), hS.2⟩)

theorem opt_mono : Monotone (opt s f w) := monotone_nat_of_le_succ (opt_le_succ s f w)

/-- **The Bellman recurrence** for weighted interval scheduling. -/
theorem opt_succ {j p : ℕ} (hp : IsPred s f j p) :
    opt s f w (j + 1) = max (opt s f w j) (w j + opt s f w p) := by
  apply le_antisymm
  · apply sup'_le
    intro S hS
    rw [mem_feasible] at hS
    by_cases hj : j ∈ S
    · apply le_max_of_le_right
      rw [← add_sum_erase S w hj]
      refine add_le_add le_rfl (le_opt s f w ?_)
      rw [mem_feasible]
      refine ⟨fun i hi => ?_, fun a ha b hb hab => hS.2 a (mem_of_mem_erase ha) b
        (mem_of_mem_erase hb) hab⟩
      have hij : i ≠ j := ne_of_mem_erase hi
      have hi' := mem_range.1 (hS.1 (mem_of_mem_erase hi))
      have hlt : i < j := by omega
      exact mem_range.2 ((hp.2 i hlt).1 (hS.2 i (mem_of_mem_erase hi) j hj hlt))
    · apply le_max_of_le_left
      apply le_opt
      rw [mem_feasible]
      refine ⟨fun i hi => ?_, hS.2⟩
      have hi' := mem_range.1 (hS.1 hi)
      have : i ≠ j := fun h => hj (h ▸ hi)
      exact mem_range.2 (by omega)
  · have hpj := hp.1
    apply max_le (opt_le_succ s f w j)
    obtain ⟨T, hT, h⟩ := exists_opt s f w p
    rw [mem_feasible] at hT
    have hjT : j ∉ T := fun h => by have := mem_range.1 (hT.1 h); omega
    rw [← h, ← sum_insert hjT]
    apply le_opt
    rw [mem_feasible]
    have hlt : ∀ i ∈ T, i < j := fun i hi => by have := mem_range.1 (hT.1 hi); omega
    refine ⟨fun i hi => ?_, fun a ha b hb hab => ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · exact self_mem_range_succ i
      · exact mem_range.2 (by have := hlt i hi; omega)
    · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · omega
      · have := hlt b hb'; omega
      · exact (hp.2 a (hlt a ha')).2 (mem_range.1 (hT.1 ha'))
      · exact hT.2 a ha' b hb' hab

end WeightedIntervalScheduling
