/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Count
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# The Boyer–Moore majority vote algorithm

Scan a list keeping a candidate `c` and a counter `k`: on reading `x`,
if `k = 0` adopt `x` with counter `1`, else increment when `x = c` and decrement otherwise.

* `MajorityVote.invariant`: after reading a prefix `l` in state `(c, k)`, every `y` satisfies
  `2 · count y l + k ≤ |l| + (if y = c then 2k else 0)` — the prefix splits into `k` copies of
  `c` and pairs of distinct elements;
* `MajorityVote.majority`: if some `m` occurs in more than half the positions, the final
  candidate is `m`.

One pass and `O(1)` memory find the only possible majority element; a second pass verifies it.

## References

* R. S. Boyer, J S. Moore, *MJRTY — a fast majority vote algorithm*, 1981/1991.
-/

namespace MajorityVote

variable {α : Type*} [DecidableEq α]

/-- One step of the scan. -/
def step (s : α × ℕ) (x : α) : α × ℕ :=
  if s.2 = 0 then (x, 1) else if x = s.1 then (s.1, s.2 + 1) else (s.1, s.2 - 1)

/-- The state after scanning `l` from candidate `c₀` with counter `0`. -/
def run (c₀ : α) (l : List α) : α × ℕ := l.foldl step (c₀, 0)

/-- The pairing invariant. -/
def Inv (l : List α) (s : α × ℕ) : Prop :=
  s.2 ≤ l.length ∧ ∀ y, 2 * l.count y + s.2 ≤ l.length + if y = s.1 then 2 * s.2 else 0

theorem inv_step {l : List α} {s : α × ℕ} (h : Inv l s) (x : α) : Inv (l ++ [x]) (step s x) := by
  obtain ⟨hk, hy⟩ := h
  obtain ⟨c, k⟩ := s
  simp only at hk hy
  refine ⟨?_, fun y => ?_⟩
  · unfold step; simp only [List.length_append, List.length_singleton]
    split_ifs <;> simp only <;> omega
  · have := hy y
    clear hy
    have hc : List.count y [x] = if y = x then 1 else 0 := by
      by_cases h : y = x
      · simp [h]
      · simp [h, Ne.symm h]
    rw [List.count_append, List.length_append, List.length_singleton, hc]
    clear hc
    by_cases hk0 : k = 0 <;> by_cases hxc : x = c <;> by_cases hyc : y = c <;>
      by_cases hxy : y = x <;> simp_all [step] <;> omega

theorem invariant (c₀ : α) (l : List α) : Inv l (run c₀ l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨le_rfl, fun y => by simp [run]⟩
  | append_singleton l x ih =>
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step ih x

/-- **Boyer–Moore.** A strict majority element is the final candidate. -/
theorem majority (c₀ : α) {l : List α} {m : α} (hm : l.length < 2 * l.count m) :
    (run c₀ l).1 = m := by
  by_contra hne
  have := (invariant c₀ l).2 m
  rw [ite_eq_right (Ne.symm hne)] at this
  omega

end MajorityVote
