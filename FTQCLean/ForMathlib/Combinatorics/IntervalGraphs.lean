/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Interval graphs: colouring and piercing

A finite family of closed intervals `[l i, r i]` (`l i ≤ r i`) indexed by a finset `s`.

* `IntervalGraphs.exists_coloring`: if every point lies in at most `d` intervals, the greedy
  algorithm (by left endpoints) properly colours the intersection graph with `d` colours — so
  interval graphs are perfect: `χ = ω` (`IntervalGraphs.card_le_of_coloring` is the matching
  lower bound);
* `IntervalGraphs.exists_disjoint_piercing`: the earliest-deadline greedy produces a pairwise
  disjoint subfamily `D` and a set of points `P` meeting every interval with `|P| ≤ |D|`;
  together with `IntervalGraphs.card_le_card_piercing` this is the **min-max duality**
  "maximum number of disjoint intervals = minimum number of piercing points".
-/

namespace IntervalGraphs

open Finset

variable {ι : Type*} (l r : ι → ℝ)

/-- The intervals of `s` containing the point `x`. -/
noncomputable def through (s : Finset ι) (x : ℝ) : Finset ι := s.filter fun i => l i ≤ x ∧ x ≤ r i

/-- **Greedy colouring of interval graphs.** -/
theorem exists_coloring (hlr : ∀ i, l i ≤ r i) (d : ℕ) (s : Finset ι)
    (hd : ∀ x, (through l r s x).card ≤ d) :
    ∃ c : ι → ℕ, (∀ i ∈ s, c i < d) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i ≤ r j → l j ≤ r i → c i ≠ c j := by
  classical
  induction s using Finset.induction_on_max_value l with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨c, hc, hproper⟩ := ih fun x =>
      le_trans (card_le_card (filter_subset_filter _ (subset_insert a s))) (hd x)
    -- the intervals of `s` meeting `a` all contain the point `l a`
    set N := s.filter fun j => l a ≤ r j
    have hN : (insert a N).card ≤ d := by
      refine le_trans (card_le_card ?_) (hd (l a))
      intro j hj
      simp only [through, mem_filter]
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨mem_insert_self _ _, le_rfl, hlr _⟩
      · obtain ⟨hjs, hj⟩ := mem_filter.mp hj
        exact ⟨mem_insert_of_mem hjs, hmax j hjs, hj⟩
    have haN : a ∉ N := fun h => ha (mem_filter.mp h).1
    rw [card_insert_of_notMem haN] at hN
    have hlt : (N.image c).card < (range d).card := by
      rw [card_range]; exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨k, hk, hkN⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c a k, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hk
      · rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]; exact hc i hi
    · have key : ∀ j ∈ s, l a ≤ r j → k ≠ c j := fun j hj hj' h =>
        hkN (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hj'⟩, h.symm⟩)
      intro i hi j hj hij h1 h2
      rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hj with hj' | hj'
      · exact absurd (hi'.trans hj'.symm) hij
      · rw [hi', Function.update_self, Function.update_of_ne (fun h : j = a => ha (h ▸ hj'))]
        exact key j hj' (hi' ▸ h1)
      · rw [hj', Function.update_self, Function.update_of_ne (fun h : i = a => ha (h ▸ hi'))]
        exact (key i hi' (hj' ▸ h2)).symm
      · rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi')),
          Function.update_of_ne (fun h : j = a => ha (h ▸ hj'))]
        exact hproper i hi' j hj' hij h1 h2

/-- The matching lower bound: intervals through a common point need distinct colours. -/
theorem card_le_of_coloring (s : Finset ι) (x : ℝ) {d : ℕ} (c : ι → ℕ)
    (hc : ∀ i ∈ s, c i < d)
    (hproper : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i ≤ r j → l j ≤ r i → c i ≠ c j) :
    (through l r s x).card ≤ d := by
  calc (through l r s x).card = ((through l r s x).image c).card := by
        refine (card_image_of_injOn fun i hi j hj hij => ?_).symm
        simp only [through, coe_filter, Set.mem_ofPred_eq] at hi hj
        by_contra hne
        exact hproper i hi.1 j hj.1 hne (by linarith) (by linarith) hij
    _ ≤ (range d).card := card_le_card fun k hk => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (hc i (mem_filter.mp hi).1)
    _ = d := card_range d

/-- **Earliest-deadline greedy**: a disjoint subfamily and a piercing set of no larger size. -/
theorem exists_disjoint_piercing (hlr : ∀ i, l i ≤ r i) (s : Finset ι) :
    ∃ D ⊆ s, ∃ P : Finset ℝ, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → r i < l j ∨ r j < l i) ∧
      (∀ i ∈ s, ∃ x ∈ P, l i ≤ x ∧ x ≤ r i) ∧ P.card ≤ D.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, ∅, by simp, by simp, le_rfl⟩
    obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image s r hne
    set s' := s.filter fun j => r i₀ < l j
    have hss : s' ⊂ s := by
      refine (filter_ssubset).mpr ⟨i₀, hi₀, ?_⟩
      have := hlr i₀; linarith
    obtain ⟨D, hD, P, hdisj, hpierce, hcard⟩ := ih s' hss
    have hi₀D : i₀ ∉ D := fun h => by
      have := (mem_filter.mp (hD h)).2; have := hlr i₀; linarith
    refine ⟨insert i₀ D, insert_subset hi₀ (hD.trans (filter_subset _ _)), insert (r i₀) P,
      ?_, ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hj with hj' | hj'
      · exact absurd (hi'.trans hj'.symm) hij
      · subst hi'; exact Or.inl (mem_filter.mp (hD hj')).2
      · subst hj'; exact Or.inr (mem_filter.mp (hD hi')).2
      · exact hdisj i hi' j hj' hij
    · intro i hi
      by_cases h : r i₀ < l i
      · obtain ⟨x, hx, hx'⟩ := hpierce i (mem_filter.mpr ⟨hi, h⟩)
        exact ⟨x, mem_insert_of_mem hx, hx'⟩
      · exact ⟨r i₀, mem_insert_self _ _, by linarith, hmin i hi⟩
    · rw [card_insert_of_notMem hi₀D]
      exact le_trans (card_insert_le _ _) (by omega)

/-- **Weak duality**: a disjoint subfamily is at most as large as any piercing set. -/
theorem card_le_card_piercing (D : Finset ι) (P : Finset ℝ)
    (hdisj : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → r i < l j ∨ r j < l i)
    (hpierce : ∀ i ∈ D, ∃ x ∈ P, l i ≤ x ∧ x ≤ r i) : D.card ≤ P.card := by
  classical
  choose! f hf using hpierce
  refine card_le_card_of_injOn f (fun i hi => (hf i hi).1) fun i hi j hj hij => ?_
  by_contra hne
  have h1 := (hf i hi).2
  have h2 := (hf j hj).2
  rw [hij] at h1
  rcases hdisj i hi j hj hne with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Min-max duality for intervals**: some disjoint subfamily is as large as some piercing
set, hence as large as the smallest piercing set. -/
theorem max_disjoint_eq_min_piercing (hlr : ∀ i, l i ≤ r i) (s : Finset ι) :
    ∃ D ⊆ s, ∃ P : Finset ℝ, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → r i < l j ∨ r j < l i) ∧
      (∀ i ∈ s, ∃ x ∈ P, l i ≤ x ∧ x ≤ r i) ∧ P.card = D.card := by
  obtain ⟨D, hD, P, hdisj, hpierce, hcard⟩ := exists_disjoint_piercing l r hlr s
  exact ⟨D, hD, P, hdisj, hpierce, le_antisymm hcard
    (card_le_card_piercing l r D P hdisj fun i hi => hpierce i (hD hi))⟩

end IntervalGraphs
