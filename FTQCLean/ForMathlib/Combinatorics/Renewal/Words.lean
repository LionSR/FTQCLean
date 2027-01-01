/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Union

/-!
# Marked renewal words

A word starts with a mark and ends with w unmarked slots. The empty
word is admitted. Each mark has weight t and contributes a set of
sites to the union. These boundary conditions make concatenation
of whole cycles exact.
-/

open Finset

namespace Renewal

variable {ι : Type*} [DecidableEq ι] (H : ℕ → Finset ι) (t : ℝ)
  (f : Finset ι → ℝ) {w a n : ℕ}

/-- Unnormalized expectation of a function of the union of marks. -/
noncomputable def subsets (S : Finset ℕ) : ℝ :=
  ∑ T ∈ S.powerset, t ^ T.card * f (T.biUnion H)

private theorem subsets_insert {i : ℕ} {S : Finset ℕ} (h : i ∉ S) :
    subsets H t f (insert i S) =
      subsets H t f S + t * subsets H t (fun E => f (H i ∪ E)) S := by
  unfold subsets
  rw [sum_powerset_insert h, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [card_insert_of_notMem (fun hi => h (mem_powerset.1 hT hi)), pow_succ',
    biUnion_insert, mul_assoc]

private theorem first (a n : ℕ) :
    subsets H t f (Ico a (a + n)) = f ∅ + ∑ i ∈ Ico a (a + n),
      t * subsets H t (fun E => f (H i ∪ E)) (Ico (i + 1) (a + n)) := by
  induction n generalizing a with
  | zero => simp [subsets]
  | succ n ih =>
    have he : Ico a (a + (n + 1)) = insert a (Ico (a + 1) (a + 1 + n)) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    have hn : a ∉ Ico (a + 1) (a + 1 + n) := by simp
    rw [he, subsets_insert H t f hn, sum_insert hn, ih, show a + (n + 1) = a + 1 + n by omega]
    ring

theorem subsets_const (S : Finset ℕ) (c : ℝ) :
    subsets H t (fun _ => c) S = (1 + t) ^ S.card * c := by
  rw [subsets, ← sum_mul]
  simpa only [prod_const] using congrArg (· * c) (prod_one_add (f := fun _ => t) S).symm

/-- Word on [a,a+n). If nonempty, the first mark is forced, the last
w slots are empty and the remaining slots are free. -/
noncomputable def word (w : ℕ) (a n : ℕ) : ℝ :=
  if n = 0 then f ∅ else if w < n then
    t * subsets H t (fun E => f (H a ∪ E)) (Ico (a + 1) (a + n - w)) else 0

@[simp] theorem word_zero (w a : ℕ) : word H t f w a 0 = f ∅ := by simp [word]

theorem word_short (hn : 0 < n) (h : n ≤ w) : word H t f w a n = 0 := by
  simp [word, hn.ne', not_lt.2 h]

theorem word_long (h : w < n) :
    word H t f w a n =
      t * subsets H t (fun E => f (H a ∪ E)) (Ico (a + 1) (a + n - w)) := by
  simp [word, h, show n ≠ 0 by omega]

/-- The mass of a word depends only on its length. -/
noncomputable def total (w : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else if w < n then t * (1 + t) ^ (n - w - 1) else 0

theorem word_const (w a n : ℕ) (c : ℝ) : word H t (fun _ => c) w a n = total w t n * c := by
  simp only [word, total, subsets_const, Nat.card_Ico,
    show a + n - w - (a + 1) = n - w - 1 by omega, ite_mul, one_mul, zero_mul, mul_assoc]

theorem total_nonneg (ht : 0 ≤ t) (w n : ℕ) : 0 ≤ total w t n := by
  unfold total
  split_ifs <;> positivity

/-- Partition by the distance to the next mark, using n if there
are no further marks. -/
theorem next_mark (h : w < n) (a : ℕ) :
    word H t f w a n =
      t * ∑ d ∈ Ico 1 (n + 1), word H t (fun E => f (H a ∪ E)) w (a + d) (n - d) := by
  have hf := first H t (fun E => f (H a ∪ E)) (a + 1) (n - w - 1)
  rw [show a + 1 + (n - w - 1) = a + n - w by omega] at hf
  rw [word_long H t f h, hf, sum_Ico_succ_top (by omega : 1 ≤ n), Nat.sub_self,
    word_zero, add_comm (f _)]
  congr 2
  rw [← sum_subset (show Ico 1 (n - w) ⊆ Ico 1 n from fun i hi => by
    simp only [mem_Ico] at hi ⊢; omega) (by
      intro d hd hn
      simp only [mem_Ico] at hd hn
      exact word_short H t _ (by omega) (by omega))]
  have hs := sum_Ico_add (fun i => t * subsets H t
    (fun E => f (H a ∪ (H i ∪ E))) (Ico (i + 1) (a + n - w))) 1 (n - w) a
  rw [Nat.add_comm 1 a, show n - w + a = a + n - w by omega] at hs
  rw [← hs]
  refine sum_congr rfl fun d hd => ?_
  rw [word_long H t _ (by have := mem_Ico.1 hd; omega : w < n - d),
    show a + d + (n - d) - w = a + n - w by have := mem_Ico.1 hd; omega]

end Renewal
