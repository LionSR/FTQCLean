/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Partition

/-!
# Labels forced by a small local graph

The double sites have distinct endpoints, and neither endpoint
can be a star center. All anticommutation pairs from the double
sites and triangles are distinct as unordered pairs.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}
  {a b c j k : κ}

namespace Frame

theorem pair_of_small (h : Frame g i A B C) (ha : #A ≤ 1) (hb : #B ≤ 1) (hc : #C ≤ 1)
    (he : cross g i j k ≠ 0) : ∃ t, labels g (i, t) = {j, k} := by
  have aux {X Y Z : Finset κ} (f : Frame g i X Y Z) (hx : #X ≤ 1) (hy : #Y ≤ 1)
      (hj : j ∈ X) (hk : k ∈ Y) : ∃ t, labels g (i, t) = {j, k} := by
    obtain ⟨t, ht⟩ := f.labC
    have h1 : {j} = X := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa)
    have h2 : {k} = Y := eq_of_subset_of_card_le (singleton_subset_iff.mpr hk) (by simpa)
    rw [← h1, ← h2, singleton_union] at ht
    exact ⟨t, ht⟩
  have hj := cross_active he
  have hk := mem_opponents.mpr he
  rw [h.cover, mem_union, mem_union] at hj
  rcases hj with (hj | hj) | hj
  · rw [h.oppA j hj, mem_union] at hk
    exact hk.elim (aux h ha hb hj) (aux h.rotate.rotate.swap ha hc hj)
  · rw [h.oppB j hj, mem_union] at hk
    exact hk.elim (aux h.swap hb ha hj) (aux h.rotate hb hc hj)
  rw [h.oppC j hj, mem_union] at hk
  exact hk.elim (aux h.rotate.rotate hc ha hj) (aux h.rotate.swap hc hb hj)

theorem ends (h : Frame g i {a} {b} ∅) :
    active g i = {a, b} ∧ a ≠ b ∧ oddRows g i = active g i ∧
      ∀ j ∈ active g i, ∃ t, labels g (i, t) = {j} := by
  have hn : a ≠ b := by simpa using h.ab
  have ha : active g i = {a, b} := by simpa using h.cover
  refine ⟨ha, hn, ?_, ?_⟩
  · refine Subset.antisymm (oddRows_subset _ _) ?_
    rw [ha]
    intro j hj
    rw [mem_oddRows]
    rcases mem_insert.mp hj with rfl | hj
    · simp [h.oppA _ (mem_singleton_self _)]
    obtain rfl := mem_singleton.mp hj
    simp [h.oppB _ (mem_singleton_self _)]
  rw [ha]
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · simpa using h.labB
  obtain rfl := mem_singleton.mp hj
  simpa using h.labA

theorem no_odd (h : Frame g i {a} {b} {c}) : oddRows g i = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have hm := oddRows_subset _ _ hj
  rw [h.cover, mem_union, mem_union] at hm
  rw [mem_oddRows] at hj
  rcases hm with (h' | h') | h'
  · rw [h.oppA j h', card_union_of_disjoint h.bc, card_singleton, card_singleton,
      Nat.cast_add, F2.add_self] at hj
    exact hj rfl
  · rw [h.oppB j h', card_union_of_disjoint h.ac, card_singleton, card_singleton,
      Nat.cast_add, F2.add_self] at hj
    exact hj rfl
  · rw [h.oppC j h', card_union_of_disjoint h.ab, card_singleton, card_singleton,
      Nat.cast_add, F2.add_self] at hj
    exact hj rfl

theorem leaves (h : Frame g i {a} {b, c} ∅) (hn : b ≠ c) :
    oddRows g i = {b, c} ∧ active g i \ oddRows g i = {a} ∧
      ∃ t, labels g (i, t) = {a} := by
  have he : oddRows g i = {b, c} := by
    apply Subset.antisymm
    · intro j hj
      have hm := oddRows_subset _ _ hj
      rw [h.cover, union_empty, mem_union] at hm
      rcases hm with h' | h'
      · rw [mem_oddRows, h.oppA j h', union_empty, card_pair hn] at hj
        exact (hj (by decide)).elim
      exact h'
    intro j hj
    simp [mem_oddRows, h.oppB j hj]
  refine ⟨he, ?_, by simpa using h.labB⟩
  rw [he, h.cover, union_empty, union_sdiff_right, sdiff_eq_self_of_disjoint h.ab]

end Frame

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

theorem edge_load (hi : i ∈ D) : siteLoad g i = 2 := by
  obtain ⟨a, b, f⟩ := h.edge i hi
  simp [f.load]

theorem tri_load (hi : i ∈ T) : siteLoad g i = 3 := by
  obtain ⟨a, b, c, f⟩ := h.tri i hi
  simp [f.load]

theorem edge_odd (hi : i ∈ D) : oddRows g i = active g i := by
  obtain ⟨a, b, f⟩ := h.edge i hi
  exact f.ends.2.2.1

theorem tri_even (hi : i ∈ T) : oddRows g i = ∅ := by
  obtain ⟨a, b, c, f⟩ := h.tri i hi
  exact f.no_odd

theorem repeated_pair {l : ι} (hi : i ∈ D ∪ T) (hl : l ∈ D ∪ T)
    (hi' : cross g i j k ≠ 0) (hl' : cross g l j k ≠ 0) : i = l := by
  have lab (r : ι) (hr : r ∈ D ∪ T) (he : cross g r j k ≠ 0) :
      ∃ t, labels g (r, t) = {j, k} := by
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨a, b, f⟩ := h.edge r hr
      exact f.pair_of_small (by simp) (by simp) (by simp) he
    obtain ⟨a, b, c, f⟩ := h.tri r hr
    exact f.pair_of_small (by simp) (by simp) (by simp) he
  obtain ⟨t, ht⟩ := lab i hi hi'
  obtain ⟨u, hu⟩ := lab l hl hl'
  exact h.unique i (mem_union_left _ hi) l (mem_union_left _ hl) t u (ht.trans hu.symm)

theorem endpoints : (D : Set ι).PairwiseDisjoint (active g) := by
  intro i hi l hl hn
  refine disjoint_left.mpr fun j hji hjl => hn ?_
  obtain ⟨a, b, f⟩ := h.edge i hi
  obtain ⟨c, d, r⟩ := h.edge l hl
  obtain ⟨t, ht⟩ := f.ends.2.2.2 j hji
  obtain ⟨u, hu⟩ := r.ends.2.2.2 j hjl
  exact h.unique i (mem_union_left _ (mem_union_left _ hi)) l
    (mem_union_left _ (mem_union_left _ hl)) t u (ht.trans hu.symm)

end SitePartition

end Symp.Checks.Corners
