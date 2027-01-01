/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Several computations that run at the same time

Components `i`, such as factories and a storage, run on disjoint qubits with a common clock. What
one of them does at the time `n` may depend on the outcomes of **all** components at earlier times.
At equal times no component sees the others. Then the joint law of the records is the product of the
weights of the components, each computed with the operations that are chosen on the joint record.

## Main statements

* `CausalProduct.Clock`: the part of a record that is known before the time `n`.
* `CausalProduct.Normalized`: whatever the other components answer causally to the outcomes of `i`,
  the probabilities of the records of `i` sum to one.
* `CausalProduct.sum_prod`: then the products of the weights sum to one over the joint records.

## Proof

The other components cannot influence the past. If two answers agree before the time `n`, then a
record of `i` up to the time `n` has the same probability for both: use one answer on this record
and the other one on all other records, and compare the sums (`Normalized.past_congr`). So a joint
record up to the time `n` has a probability, which is a product. The sum over the joint records with
a given past is found by going back in time from the end (`sum_prod_past`).
-/

open Finset

namespace CausalProduct

/-- **What is known of a record before a time.** `cut n a` is the record `a` with its outcomes at
the times `n` and later removed. -/
structure Clock (R : Type*) where
  /-- The record before the time `n`. -/
  cut : ℕ → R → R
  cut_cut : ∀ m n a, m ≤ n → cut m (cut n a) = cut m a
  cut_self : ∀ n a, cut n (cut n a) = cut n a := fun n a => cut_cut n n a le_rfl
  zero : ∀ a b, cut 0 a = cut 0 b

theorem Clock.mono {R : Type*} (c : Clock R) {m n : ℕ} (h : m ≤ n) {a b : R}
    (hab : c.cut n a = c.cut n b) : c.cut m a = c.cut m b := by
  rw [← c.cut_cut m n a h, hab, c.cut_cut m n b h]

variable {I : Type*} [DecidableEq I] {R : I → Type*} (c : ∀ i, Clock (R i))

/-- **The component `i` has total probability one**, whatever the others do. The weight `f s` of its
record `s i` depends on the joint record `s`. A causal answer `g` of the other components gives a
joint record `g a` for each record `a` of `i`, and their outcomes before a time depend only on those
of `i` before this time. -/
def Normalized [∀ i, Fintype (R i)] (i : I) (f : (∀ j, R j) → ℝ) : Prop :=
  ∀ g : R i → ∀ j, R j, (∀ a, g a i = a) →
    (∀ m a a', (c i).cut m a = (c i).cut m a' → ∀ j, (c j).cut m (g a j) = (c j).cut m (g a' j)) →
      ∑ a, f (g a) = 1

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- The probability that the component `i` has the record `s i` before the time `n`, if the others
have the records in `s`. -/
def past (i : I) (f : (∀ j, R j) → ℝ) (n : ℕ) (s : ∀ j, R j) : ℝ :=
  ∑ a with (c i).cut n a = (c i).cut n (s i), f (Function.update s i a)

variable {c}

/-- **No influence on the past**: the probability of a record of `i` before the time `n + 1` does
not depend on the outcomes of the others at the times `n` and later. -/
theorem Normalized.past_congr {i : I} {f : (∀ j, R j) → ℝ} (hf : Normalized c i f) (n : ℕ)
    {s s' : ∀ j, R j} (hi : (c i).cut (n + 1) (s i) = (c i).cut (n + 1) (s' i))
    (h : ∀ j, (c j).cut n (s j) = (c j).cut n (s' j)) :
    past c i f (n + 1) s = past c i f (n + 1) s' := by
  have h1 := hf (fun a => if (c i).cut (n + 1) a = (c i).cut (n + 1) (s i)
      then Function.update s i a else Function.update s' i a)
    (fun a => by split_ifs <;> simp) fun m a a' haa j => by
      by_cases hj : j = i
      · subst hj
        have h2 : ∀ a, (if (c j).cut (n + 1) a = (c j).cut (n + 1) (s j)
            then Function.update s j a else Function.update s' j a) j = a := fun a => by
          split_ifs <;> simp
        simpa only [h2] using haa
      · have h2 : ∀ a, (if (c i).cut (n + 1) a = (c i).cut (n + 1) (s i)
            then Function.update s i a else Function.update s' i a) j =
              if (c i).cut (n + 1) a = (c i).cut (n + 1) (s i) then s j else s' j := fun a => by
          split_ifs <;> simp [hj]
        simp only [h2]
        rcases Nat.lt_or_ge n m with hm | hm
        · have h3 := (c i).mono (Nat.succ_le_of_lt hm) haa
          rw [h3]
        · have h3 := (c j).mono hm (h j)
          split_ifs <;> simp [h3]
  have h2 := hf (fun a => Function.update s' i a) (fun a => by simp) fun m a a' haa j => by
    by_cases hj : j = i
    · subst hj
      simpa using haa
    · simp [hj]
  rw [← sum_filter_add_sum_filter_not univ
    (fun a => (c i).cut (n + 1) a = (c i).cut (n + 1) (s i))] at h1 h2
  have h3 : ∑ a with (c i).cut (n + 1) a = (c i).cut (n + 1) (s i),
      f (if (c i).cut (n + 1) a = (c i).cut (n + 1) (s i)
        then Function.update s i a else Function.update s' i a) = past c i f (n + 1) s :=
    sum_congr rfl fun a ha => by rw [ite_eq_left (mem_filter.1 ha).2]
  have h4 : ∑ a with ¬ (c i).cut (n + 1) a = (c i).cut (n + 1) (s i),
      f (if (c i).cut (n + 1) a = (c i).cut (n + 1) (s i)
        then Function.update s i a else Function.update s' i a) =
      ∑ a with ¬ (c i).cut (n + 1) a = (c i).cut (n + 1) (s i), f (Function.update s' i a) :=
    sum_congr rfl fun a ha => by rw [ite_eq_right (mem_filter.1 ha).2]
  rw [h3, h4] at h1
  rw [past, past, ← hi]
  exact add_right_cancel (h1.trans h2.symm)

/-- The probability of a record of `i` before a time is the sum over its records before the next. -/
theorem sum_past_succ (i : I) (f : (∀ j, R j) → ℝ) (n : ℕ) (s : ∀ j, R j) :
    ∑ b with (c i).cut (n + 1) b = b ∧ (c i).cut n b = (c i).cut n (s i),
      past c i f (n + 1) (Function.update s i b) = past c i f n s := by
  have h1 : ∀ a ∈ univ.filter (fun a => (c i).cut n a = (c i).cut n (s i)),
      (c i).cut (n + 1) a ∈ univ.filter
        fun b => (c i).cut (n + 1) b = b ∧ (c i).cut n b = (c i).cut n (s i) := fun a ha =>
    mem_filter.2 ⟨mem_univ _, (c i).cut_self _ _,
      ((c i).cut_cut _ _ _ n.le_succ).trans (mem_filter.1 ha).2⟩
  rw [past, ← sum_fiberwise_of_maps_to h1]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨-, hb1, hb2⟩ := mem_filter.1 hb
  rw [past]
  refine sum_congr ?_ fun a _ => by rw [Function.update_idem]
  ext a
  simp only [Function.update_self, mem_filter, mem_univ, true_and, hb1]
  exact ⟨fun h => ⟨((c i).cut_cut _ _ _ n.le_succ).symm.trans (by rw [h, hb2]), h⟩, fun h => h.2⟩

variable [Fintype I]

/-- The sum of the products of the weights over the joint records with a given past. -/
theorem sum_prod_past {f : I → (∀ j, R j) → ℝ} (hf : ∀ i, Normalized c i (f i)) {N : ℕ}
    (hN : ∀ i a, (c i).cut N a = a) (n : ℕ) (hn : n ≤ N) (s : ∀ j, R j) :
    ∑ s' with ∀ i, (c i).cut n (s' i) = (c i).cut n (s i), ∏ i, f i s' =
      ∏ i, past c i (f i) n s := by
  induction hn using Nat.decreasingInduction generalizing s with
  | self =>
    have h1 : (univ.filter fun s' : ∀ j, R j =>
        ∀ i, (c i).cut N (s' i) = (c i).cut N (s i)) = {s} := by
      ext s'
      simp only [hN, mem_filter, mem_univ, true_and, mem_singleton, funext_iff]
    rw [h1, sum_singleton]
    refine prod_congr rfl fun i _ => ?_
    simp only [past, hN, sum_filter, sum_ite_eq', mem_univ, ite_true, Function.update_eq_self]
  | of_succ n _ ih =>
    set B : ∀ i, Finset (R i) := fun i =>
      univ.filter fun b => (c i).cut (n + 1) b = b ∧ (c i).cut n b = (c i).cut n (s i) with hB
    have h1 : ∀ s' ∈ univ.filter (fun s' : ∀ j, R j =>
        ∀ i, (c i).cut n (s' i) = (c i).cut n (s i)),
        (fun i => (c i).cut (n + 1) (s' i)) ∈ Fintype.piFinset B := fun s' hs =>
      Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, (c i).cut_self _ _,
        ((c i).cut_cut _ _ _ n.le_succ).trans ((mem_filter.1 hs).2 i)⟩
    rw [← sum_fiberwise_of_maps_to h1]
    refine Eq.trans (sum_congr rfl fun b hb => ?_)
      ((prod_univ_sum B fun i x => past c i (f i) (n + 1) (Function.update s i x)).symm.trans
        (prod_congr rfl fun i _ => sum_past_succ i (f i) n s))
    have hb := fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hb i)).2
    refine Eq.trans ?_ ((ih b).trans (prod_congr rfl fun i _ => (hf i).past_congr n (by simp)
      fun j => ?_))
    · refine sum_congr ?_ fun _ _ => rfl
      ext s'
      simp only [mem_filter, mem_univ, true_and, funext_iff, (hb _).1]
      exact ⟨fun h => h.2, fun h => ⟨fun i => by
        rw [← (c i).cut_cut _ _ (s' i) n.le_succ, h i, (hb i).2], h⟩⟩
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, (hb j).2]

omit [∀ i, DecidableEq (R i)] in
/-- **Components with a common clock.** Every component may use the earlier outcomes of all others.
The products of their weights sum to one over the joint records. -/
theorem sum_prod {f : I → (∀ j, R j) → ℝ} (hf : ∀ i, Normalized c i (f i)) {N : ℕ}
    (hN : ∀ i a, (c i).cut N a = a) [∀ i, Nonempty (R i)] : ∑ s, ∏ i, f i s = 1 := by
  classical
  let s₀ : ∀ i, R i := fun i => Classical.arbitrary _
  have h := sum_prod_past hf hN 0 (Nat.zero_le N) s₀
  rw [filter_true_of_mem fun s _ i => (c i).zero _ _] at h
  refine h.trans (prod_eq_one fun i _ => ?_)
  rw [past, filter_true_of_mem fun a _ => (c i).zero _ _]
  refine hf i (fun a => Function.update s₀ i a) (fun a => by simp) fun m a a' haa j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using haa
  · simp [hj]

end CausalProduct
