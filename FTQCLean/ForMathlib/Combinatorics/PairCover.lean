/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Completing an edge set to an edge cover

Pair up the isolated vertices, using one more edge if their
number is odd. Outside the cover, each vertex loses at least
one of its incident pairs. This is useful for capping the
degree in a family of local-stochastic witnesses.
-/

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {A : Finset (Finset ι)} {Z : Finset ι}

theorem cover_vertices_by_pairs (hn : 2 ≤ Fintype.card ι) (hz : #Z ≤ 2 * k) :
    ∃ B ⊆ (univ : Finset ι).powersetCard 2, #B ≤ k ∧ Z ⊆ B.biUnion id := by
  induction k generalizing Z with
  | zero =>
    have he : Z = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, empty_subset _, le_rfl, by simp [he]⟩
  | succ k ih =>
    rcases le_total #Z 2 with hs | hs
    · obtain ⟨U, hu, hu', he⟩ := exists_subsuperset_card_eq (subset_univ Z) hs (by simpa)
      refine ⟨{U}, singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨hu', he⟩), by simp, ?_⟩
      exact fun i hi => mem_biUnion.mpr ⟨U, mem_singleton_self _, hu hi⟩
    obtain ⟨U, hu, he⟩ := exists_subset_card_eq hs
    obtain ⟨B, hb, hc, hd⟩ := ih (Z := Z \ U) (by rw [card_sdiff_of_subset hu]; omega)
    refine ⟨insert U B, insert_subset (mem_powersetCard.mpr ⟨subset_univ _, he⟩) hb,
      (card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_⟩
    intro i hi
    by_cases h : i ∈ U
    · exact mem_biUnion.mpr ⟨U, mem_insert_self _ _, h⟩
    obtain ⟨V, hv, hh⟩ := mem_biUnion.mp (hd (mem_sdiff.mpr ⟨hi, h⟩))
    exact mem_biUnion.mpr ⟨V, mem_insert_of_mem hv, hh⟩

/-- Complete the given family to an edge cover of size at most
`k` under the exact numerical feasibility condition. -/
theorem extend_pair_cover (hn : 2 ≤ Fintype.card ι) (ha : A ⊆ (univ : Finset ι).powersetCard 2)
    (hc : 2 * #A + Fintype.card ι ≤ 2 * k + #(A.biUnion id)) :
    ∃ B ⊆ (univ : Finset ι).powersetCard 2, A ⊆ B ∧ #B ≤ k ∧ ∀ i, ∃ U ∈ B, i ∈ U := by
  have hh := card_le_univ (A.biUnion id)
  obtain ⟨B, hb, he, ht⟩ := cover_vertices_by_pairs hn (Z := (A.biUnion id)ᶜ)
    (k := k - #A) (by rw [card_compl]; omega)
  refine ⟨A ∪ B, union_subset ha hb, subset_union_left,
    (card_union_le _ _).trans (by omega), ?_⟩
  intro i
  by_cases hi : i ∈ A.biUnion id
  · obtain ⟨U, hu, hv⟩ := mem_biUnion.mp hi
    exact ⟨U, mem_union_left _ hu, hv⟩
  obtain ⟨U, hu, hv⟩ := mem_biUnion.mp (ht (mem_compl.mpr hi))
  exact ⟨U, mem_union_right _ hu, hv⟩

omit [Fintype ι] in
/-- A vertex can have at most one neighbor per other active
vertex. The bound also covers the empty graph. -/
theorem pair_degree (ha : ∀ U ∈ A, #U = 2) (i : ι) :
    #(A.filter (i ∈ ·)) ≤ #(A.biUnion id) - 1 := by
  let X := A.biUnion id
  by_cases hi : i ∈ X
  · have hh : A.filter (i ∈ ·) ⊆ (X.powersetCard 2).filter (i ∈ ·) := by
      intro U hu
      obtain ⟨hu, hm⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨fun _ h => mem_biUnion.mpr ⟨U, hu, h⟩, ha _ hu⟩, hm⟩
    have he : #((X.powersetCard 2).filter (i ∈ ·)) = #X - 1 := by
      simpa using card_filter_powersetCard_subset {i} X 2
        (singleton_subset_iff.mpr hi) (by simp)
    exact (card_le_card hh).trans_eq he
  have he : A.filter (i ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro U hu
    obtain ⟨hu, hm⟩ := mem_filter.mp hu
    exact hi (mem_biUnion.mpr ⟨U, hu, hm⟩)
  rw [he, card_empty]
  exact Nat.zero_le _

end Finset
