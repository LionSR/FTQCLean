/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MatroidGreedy

/-!
# Scheduling unit jobs with deadlines is a matroid

Jobs `Fin N` take one time unit each; job `j` must finish by its deadline `d j`, i.e. occupy a
slot `s j < d j` (slots `0, 1, 2, …`), at most one job per slot. A set `A` of jobs is
**schedulable** if its jobs can all be put in distinct slots before their deadlines.

* `UnitJobScheduling.schedulable_iff`: `A` is schedulable iff for every `t` at most `t` of its
  jobs have deadline `≤ t` (an earliest-deadline-first assignment realizes the schedule).
* `UnitJobScheduling.aug`: schedulable sets satisfy the matroid augmentation property.
* `UnitJobScheduling.greedy_optimal`: hence (with jobs listed by nonincreasing penalty) the
  greedy algorithm, which accepts each job if the accepted set stays schedulable, finds a
  schedulable set of maximum total penalty; equivalently it minimizes the total penalty of
  late jobs.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*, §16.5.
* E. L. Lawler, *Combinatorial Optimization: Networks and Matroids* (1976).
-/

open Finset

namespace UnitJobScheduling

variable {N : ℕ} (d : Fin N → ℕ)

/-- The counting condition: at most `t` jobs of `A` have deadline `≤ t`. -/
def Indep (A : Finset (Fin N)) : Prop := ∀ t, (A.filter fun j => d j ≤ t).card ≤ t

instance : DecidablePred (Indep d) := fun A =>
  decidable_of_iff (∀ t, t < N + 1 → (A.filter fun j => d j ≤ t).card ≤ t) <| by
    constructor
    · intro h t
      by_cases ht : t ≤ N
      · exact h t (by omega)
      · exact le_trans (card_le_card (filter_subset _ _)) (by
          have := card_le_univ A; simp only [Fintype.card_fin] at this; omega)
    · exact fun h t _ => h t

/-- `A` admits a schedule: distinct slots before the deadlines. -/
def Schedulable (A : Finset (Fin N)) : Prop :=
  ∃ s : Fin N → ℕ, Set.InjOn s A ∧ ∀ j ∈ A, s j < d j

/-- The earliest-deadline-first slot of `j` in `A`: its rank in the order by
(deadline, label). -/
def edf (A : Finset (Fin N)) (j : Fin N) : ℕ :=
  (A.filter fun i => d i < d j ∨ (d i = d j ∧ i < j)).card

theorem schedulable_iff (A : Finset (Fin N)) : Schedulable d A ↔ Indep d A := by
  constructor
  · rintro ⟨s, hinj, hs⟩ t
    have hmap : ∀ j ∈ A.filter (fun j => d j ≤ t), s j ∈ range t := by
      intro j hj
      rw [mem_filter] at hj
      exact mem_range.2 (lt_of_lt_of_le (hs j hj.1) hj.2)
    have := card_le_card_of_injOn s hmap (hinj.mono (by
      intro j hj; exact (mem_filter.1 hj).1))
    rwa [card_range] at this
  · intro h
    refine ⟨edf d A, ?_, ?_⟩
    · intro i hi j hj hij
      by_contra hne
      have key : ∀ a ∈ A, ∀ b ∈ A, (d a < d b ∨ (d a = d b ∧ a < b)) → edf d A a < edf d A b := by
        intro a ha b hb hab
        refine card_lt_card ⟨?_, ?_⟩
        · intro x hx
          rw [mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rcases hx.2 with h1 | ⟨h1, h2⟩ <;> rcases hab with h3 | ⟨h3, h4⟩
          · exact Or.inl (lt_trans h1 h3)
          · exact Or.inl (h3 ▸ h1)
          · exact Or.inl (h1 ▸ h3)
          · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
        · intro hsub
          have : a ∈ A.filter fun x => d x < d a ∨ (d x = d a ∧ x < a) :=
            hsub (mem_filter.2 ⟨ha, hab⟩)
          rw [mem_filter] at this
          rcases this.2 with h1 | ⟨-, h2⟩
          · exact lt_irrefl _ h1
          · exact lt_irrefl _ h2
      rcases lt_trichotomy (d i) (d j) with h1 | h1 | h1
      · exact absurd hij (key i hi j hj (Or.inl h1)).ne
      · rcases lt_trichotomy i j with h2 | h2 | h2
        · exact absurd hij (key i hi j hj (Or.inr ⟨h1, h2⟩)).ne
        · exact hne h2
        · exact absurd hij (key j hj i hi (Or.inr ⟨h1.symm, h2⟩)).ne'
      · exact absurd hij (key j hj i hi (Or.inl h1)).ne'
    · intro j hj
      have hsub : insert j (A.filter fun i => d i < d j ∨ (d i = d j ∧ i < j)) ⊆
          A.filter fun i => d i ≤ d j := by
        intro x hx
        rw [mem_insert] at hx
        rw [mem_filter]
        rcases hx with rfl | hx
        · exact ⟨hj, le_rfl⟩
        · rw [mem_filter] at hx
          rcases hx.2 with h1 | ⟨h1, -⟩
          · exact ⟨hx.1, h1.le⟩
          · exact ⟨hx.1, h1.le⟩
      have hnot : j ∉ A.filter fun i => d i < d j ∨ (d i = d j ∧ i < j) := by
        rw [mem_filter, not_and]
        rintro - (h1 | ⟨-, h2⟩)
        · exact lt_irrefl _ h1
        · exact lt_irrefl _ h2
      have := (card_le_card hsub).trans (h (d j))
      rw [card_insert_of_notMem hnot] at this
      unfold edf
      omega


theorem indep_empty : Indep d ∅ := fun t => by simp

theorem indep_mono {A B : Finset (Fin N)} (hAB : A ⊆ B) (hB : Indep d B) : Indep d A :=
  fun t => (card_le_card (filter_subset_filter _ hAB)).trans (hB t)

/-- **Augmentation.** -/
theorem aug {A B : Finset (Fin N)} (hA : Indep d A) (hB : Indep d B) (hlt : A.card < B.card) :
    ∃ x ∈ B, x ∉ A ∧ Indep d (insert x A) := by
  classical
  -- the last tight time of `A`
  have htight : ∃ T, (A.filter fun j => d j ≤ T).card = T ∧
      ∀ t, T < t → (A.filter fun j => d j ≤ t).card < t := by
    have hex : ∃ T, ∀ t, T < t → (A.filter fun j => d j ≤ t).card < t :=
      ⟨A.card, fun t ht => lt_of_le_of_lt (card_le_card (filter_subset _ _)) ht⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      exact Nat.le_zero.1 (hA 0)
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hmin
      obtain ⟨t, ht1, ht2⟩ := hmin
      have : t = Nat.find hex := by
        by_contra hne
        have := Nat.find_spec hex t (by omega)
        omega
      subst this
      exact le_antisymm (hA _) ht2
  obtain ⟨T, hT, hTgt⟩ := htight
  have hBT := hB T
  have hcount : (A.filter fun j => ¬ d j ≤ T).card < (B.filter fun j => ¬ d j ≤ T).card := by
    have h1 := card_filter_add_card_filter_not (s := A) (fun j => d j ≤ T)
    have h2 := card_filter_add_card_filter_not (s := B) (fun j => d j ≤ T)
    omega
  obtain ⟨x, hxB, hxA⟩ := exists_mem_notMem_of_card_lt_card hcount
  rw [mem_filter] at hxB
  have hxA' : x ∉ A := fun h => hxA (mem_filter.2 ⟨h, hxB.2⟩)
  refine ⟨x, hxB.1, hxA', fun t => ?_⟩
  rw [filter_insert]
  split_ifs with hxt
  · rw [card_insert_of_notMem (fun h => hxA' (mem_filter.1 h).1)]
    have := hTgt t (by omega)
    omega
  · exact hA t

/-- **Greedy is optimal for unit-job scheduling with deadlines and penalties.** With jobs listed
by nonincreasing nonnegative penalty `w`, the greedy schedulable set has maximum total penalty
among all schedulable sets. -/
theorem greedy_optimal (w : Fin N → ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    {B : Finset (Fin N)} (hB : Schedulable d B) :
    ∑ i ∈ B, w i ≤ ∑ i ∈ MatroidGreedy.G (Indep d) N, w i :=
  MatroidGreedy.greedy_optimal (Indep := Indep d) (fun _ _ h hB => indep_mono d h hB)
    (fun _ _ hA hB hlt => aug d hA hB hlt) (indep_empty d) w hw hw0
    ((schedulable_iff d B).1 hB)

/-- The greedy set is schedulable. -/
theorem greedy_schedulable : Schedulable d (MatroidGreedy.G (Indep d) N) :=
  (schedulable_iff d _).2 (MatroidGreedy.G_indep (Indep := Indep d) (indep_empty d) N)

end UnitJobScheduling
