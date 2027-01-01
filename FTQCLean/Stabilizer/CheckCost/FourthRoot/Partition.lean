/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.ShortRows

/-!
# Two and three incidences away from the exceptional sites

A nonzero syndrome for every letter leaves just three local
graphs at these sites. The two-edge stars are distinguished
by a singleton syndrome at their center. We bound the total
load of the sites where the classification is not used.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

/-- Split off the peak, the single edges `D`, triangles `T`
and two-edge stars `S`. All other sites can be charged to `E`. -/
structure SitePartition (g : κ → Symp ι F2) (p : ι) (D T S E : Finset ι) : Prop where
  commute : ∀ j k, form (g j) (g k) = 0
  peak : 3 < siteLoad g p
  off : E ⊆ univ.erase p
  cover : ∀ i, i = p ∨ i ∈ D ∨ i ∈ T ∨ i ∈ S ∨ i ∈ E
  unique : ∀ i ∈ D ∪ T ∪ S, ∀ j ∈ D ∪ T ∪ S, ∀ t u,
    labels g (i, t) = labels g (j, u) → i = j
  edge : ∀ i ∈ D, ∃ a b, Frame g i {a} {b} ∅
  tri : ∀ i ∈ T, ∃ a b c, Frame g i {a} {b} {c}
  star : ∀ i ∈ S, ∃ a b c, b ≠ c ∧ Frame g i {a} {b, c} ∅

theorem frame_of_light (hp : ∀ t, 1 ≤ #(labels g (i, t))) (hl : siteLoad g i ≤ 2) :
    ∃ a b, Frame g i {a} {b} ∅ := by
  obtain ⟨A, B, C, h, hc, hb⟩ := Frame.ordered g i
  obtain ⟨t, ht⟩ := h.labB
  have hm := hp t
  rw [ht, card_union_of_disjoint h.ac] at hm
  rw [h.load] at hl
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
  obtain ⟨b, rfl⟩ := card_eq_one.mp (show #B = 1 by omega)
  rw [card_eq_zero.mp (show #C = 0 by omega)] at h
  exact ⟨a, b, h⟩

private theorem as_triangle (hl : siteLoad g i = 3) (hs : i ∉ stars g) :
    ∃ a b c, Frame g i {a} {b} {c} := by
  obtain ⟨A, B, C, h, hc, hb⟩ := Frame.ordered g i
  obtain ⟨t, ht⟩ := h.labB
  have hm : 1 < #(labels g (i, t)) :=
    lt_of_not_ge fun he => hs (mem_filter.mpr ⟨mem_univ _, hl, t, he⟩)
  rw [ht, card_union_of_disjoint h.ac] at hm
  rw [h.load] at hl
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
  obtain ⟨b, rfl⟩ := card_eq_one.mp (show #B = 1 by omega)
  obtain ⟨c, rfl⟩ := card_eq_one.mp (show #C = 1 by omega)
  exact ⟨a, b, c, h⟩

private theorem as_star (hp : ∀ t, 1 ≤ #(labels g (i, t))) (hs : i ∈ stars g) :
    ∃ a b c, b ≠ c ∧ Frame g i {a} {b, c} ∅ := by
  obtain ⟨hl, t, hs⟩ := (mem_filter.mp hs).2
  obtain ⟨A, B, C, h, ht⟩ := Frame.of_label g i t
  have hm := hp t
  rw [ht, card_union_of_disjoint h.ab] at hm hs
  rw [h.load] at hl
  obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp (show #C = 2 by omega)
  rcases show #A = 1 ∧ #B = 0 ∨ #A = 0 ∧ #B = 1 by omega with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.mp ha
    rw [card_eq_zero.mp hb] at h
    exact ⟨a, b, c, hbc, h.rotate.rotate.swap⟩
  obtain ⟨a, rfl⟩ := card_eq_one.mp hb
  rw [card_eq_zero.mp ha] at h
  exact ⟨a, b, c, hbc, h.rotate⟩

/-- The exceptions comprise the unseparated sites and all
sites of load above three except the peak itself. -/
theorem partition_sites {U : Finset ι} (hu : SeparatedOff g U)
    (ho : ∀ j k, form (g j) (g k) = 0) (hp : 3 < siteLoad g p) :
    ∃ D T S E, SitePartition g p D T S E ∧ #(light g 2) ≤ #D + #U ∧ #S ≤ #(stars g) ∧
      (∑ i ∈ E, siteLoad g i) ≤ 4 * (∑ i ∈ univ.erase p, excess g i) + 3 * #U := by
  let D := light g 2 \ U
  let T := univ.filter fun i => siteLoad g i = 3 ∧ i ∉ stars g ∧ i ∉ U
  let S := stars g \ U
  let E := (univ.erase p).filter fun i => 3 < siteLoad g i ∨ i ∈ U
  have hc (i) (hi : i ∈ D ∪ T ∪ S) : i ∉ U := by
    rcases mem_union.mp hi with hi | hi
    · rcases mem_union.mp hi with hi | hi
      · exact (mem_sdiff.mp hi).2
      exact (mem_filter.mp hi).2.2.2
    exact (mem_sdiff.mp hi).2
  refine ⟨D, T, S, E, ⟨ho, hp, filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    card_le_card sdiff_subset, ?_⟩
  · intro i
    by_cases h : i = p
    · exact Or.inl h
    by_cases hi : 3 < siteLoad g i ∨ i ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr
        ⟨h, mem_univ _⟩, hi⟩))))
    push Not at hi
    by_cases hl : siteLoad g i ≤ 2
    · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl⟩, hi.2⟩))
    by_cases hs : i ∈ stars g
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨hs, hi.2⟩))))
    exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, by omega, hs, hi.2⟩)))
  · intro i hi j hj t u he
    exact congrArg Prod.fst (hu.unique (i, t) (j, u) (hc i hi) (hc j hj) he)
  · exact fun i hi => frame_of_light (hu.positive i) (mem_filter.mp (mem_sdiff.mp hi).1).2
  · exact fun _ hi => as_triangle (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.1
  · exact fun i hi => as_star (hu.positive i) (mem_sdiff.mp hi).1
  · have hm := card_sdiff_add_card_inter (light g 2) U
    have hl : #(light g 2 ∩ U) ≤ #U := card_le_card inter_subset_right
    unfold D
    omega
  have he : (∑ i ∈ E, siteLoad g i) ≤
      ∑ i ∈ E, (4 * excess g i + if i ∈ U then 3 else 0) := by
    refine sum_le_sum fun i hi => ?_
    unfold excess
    rcases (mem_filter.mp hi).2 with hl | hu
    · omega
    rw [ite_eq_left hu]
    omega
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul] at he
  refine he.trans (add_le_add (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))) ?_)
  rw [mul_comm 3]
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2))

end Symp.Checks.Corners
