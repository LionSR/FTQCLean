/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-!
# Interval scheduling: earliest-finish-first is optimal

Jobs `i ∈ I` occupy half-open intervals `[s i, f i)` with `s i < f i`. A set of jobs is
**compatible** if the intervals are pairwise disjoint. The greedy algorithm repeatedly takes a
job finishing first and discards the jobs starting before it finishes.

* `IntervalScheduling.greedy_subset`, `IntervalScheduling.greedy_compatible`: the greedy schedule
  is a compatible set of jobs.
* `IntervalScheduling.card_le_greedy`: it is **maximum**: every compatible set of jobs is at most
  as large (exchange argument — the first job of any compatible schedule can be replaced by the
  greedy choice, which finishes no later).
-/

namespace IntervalScheduling

open Finset

variable {ι : Type*} [DecidableEq ι] (s f : ι → ℝ)

/-- Pairwise disjoint intervals. -/
def Compatible (O : Finset ι) : Prop := ∀ i ∈ O, ∀ j ∈ O, i ≠ j → f i ≤ s j ∨ f j ≤ s i

/-- The earliest-finish-first schedule. -/
noncomputable def greedy (hsf : ∀ i, s i < f i) (I : Finset ι) : Finset ι :=
  if h : I.Nonempty then
    have g := (exists_min_image I f h).choose
    insert g (greedy hsf (I.filter fun i => f g ≤ s i))
  else ∅
termination_by I.card
decreasing_by
  refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
  have hg := (exists_min_image I f h).choose_spec.1
  have := (mem_filter.mp (hsub hg)).2
  exact absurd (hsf _) (not_lt.mpr this)

variable {s f}

lemma greedy_eq (hsf : ∀ i, s i < f i) {I : Finset ι} (h : I.Nonempty) :
    greedy s f hsf I = insert (exists_min_image I f h).choose
      (greedy s f hsf (I.filter fun i => f (exists_min_image I f h).choose ≤ s i)) := by
  rw [greedy]
  simp only [h, ↓reduceDIte]

lemma greedy_empty (hsf : ∀ i, s i < f i) : greedy s f hsf (∅ : Finset ι) = ∅ := by
  rw [greedy]
  simp

/-- The greedy schedule uses only available jobs. -/
theorem greedy_subset (hsf : ∀ i, s i < f i) : ∀ I : Finset ι, greedy s f hsf I ⊆ I := by
  intro I
  induction h : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hI : I.Nonempty
    · rw [greedy_eq hsf hI]
      set g := (exists_min_image I f hI).choose
      have hg := (exists_min_image I f hI).choose_spec.1
      have hlt : (I.filter fun i => f g ≤ s i).card < n := by
        rw [← h]
        refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
        exact absurd (hsf g) (not_lt.mpr (mem_filter.mp (hsub hg)).2)
      exact insert_subset hg ((ih _ hlt _ rfl).trans (filter_subset _ _))
    · rw [not_nonempty_iff_eq_empty.mp hI, greedy_empty]

/-- The greedy schedule is compatible. -/
theorem greedy_compatible (hsf : ∀ i, s i < f i) :
    ∀ I : Finset ι, Compatible s f (greedy s f hsf I) := by
  intro I
  induction h : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hI : I.Nonempty
    · rw [greedy_eq hsf hI]
      set g := (exists_min_image I f hI).choose
      have hg := (exists_min_image I f hI).choose_spec.1
      have hlt : (I.filter fun i => f g ≤ s i).card < n := by
        rw [← h]
        refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
        exact absurd (hsf g) (not_lt.mpr (mem_filter.mp (hsub hg)).2)
      have hrec := ih _ hlt _ rfl
      have hsub := greedy_subset hsf (I.filter fun i => f g ≤ s i)
      intro i hi j hj hij
      rw [mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · exact Or.inl (mem_filter.mp (hsub hj)).2
      · exact Or.inr (mem_filter.mp (hsub hi)).2
      · exact hrec i hi j hj hij
    · rw [not_nonempty_iff_eq_empty.mp hI, greedy_empty]
      simp [Compatible]

/-- **Earliest-finish-first is optimal**: every compatible set of jobs has at most as many jobs
as the greedy schedule. -/
theorem card_le_greedy (hsf : ∀ i, s i < f i) :
    ∀ I O : Finset ι, O ⊆ I → Compatible s f O → O.card ≤ (greedy s f hsf I).card := by
  intro I
  induction h : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    intro O hOI hO
    rcases O.eq_empty_or_nonempty with rfl | hOne
    · simp
    have hI : I.Nonempty := hOne.mono hOI
    rw [greedy_eq hsf hI]
    set g := (exists_min_image I f hI).choose
    have hg := (exists_min_image I f hI).choose_spec.1
    have hgmin := (exists_min_image I f hI).choose_spec.2
    have hlt : (I.filter fun i => f g ≤ s i).card < n := by
      rw [← h]
      refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
      exact absurd (hsf g) (not_lt.mpr (mem_filter.mp (hsub hg)).2)
    -- the first job `o` of `O`
    obtain ⟨o, ho, homin⟩ := exists_min_image O f hOne
    have hrest : O.erase o ⊆ I.filter fun i => f g ≤ s i := by
      intro j hj
      obtain ⟨hjo, hjO⟩ := mem_erase.mp hj
      refine mem_filter.mpr ⟨hOI hjO, ?_⟩
      have hfg : f g ≤ f o := hgmin o (hOI ho)
      rcases hO o ho j hjO (Ne.symm hjo) with h1 | h1
      · exact hfg.trans h1
      · exact absurd ((homin j hjO).trans h1) (not_le.mpr (hsf o))
    have hcomp : Compatible s f (O.erase o) := fun i hi j hj hij =>
      hO i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
    have hrec := ih _ hlt _ rfl _ hrest hcomp
    have hgnot : g ∉ greedy s f hsf (I.filter fun i => f g ≤ s i) := fun hm => by
      have := (mem_filter.mp (greedy_subset hsf _ hm)).2
      exact absurd (hsf g) (not_lt.mpr this)
    rw [card_insert_of_notMem hgnot, ← card_erase_add_one ho]
    omega

end IntervalScheduling
