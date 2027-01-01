/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Labels

/-!
# Odd degree forces almost all star leaves away from the peak cut

A row used on a two-check site has to be odd elsewhere.
Only the peak, star leaves and exceptions can supply this.
We count star centers separately by injectivity of singleton
labels, retaining the slack in the parity inequality.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

/-- On a star this is the singleton consisting of the center. -/
def centers (g : κ → Symp ι F2) (i : ι) := active g i \ oddRows g i

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

theorem endpoint_count : #(D.biUnion (active g)) = 2 * #D := by
  rw [card_biUnion h.endpoints, mul_comm]
  exact (sum_congr rfl (g := fun _ => 2) fun _ hi => h.edge_load hi).trans (by simp)

theorem star_load (hi : i ∈ S) : siteLoad g i = 3 := by
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  rw [f.load, card_pair hn, card_empty, card_singleton]

theorem center_label (hi : i ∈ S) {j : κ} (hj : j ∈ centers g i) :
    ∃ t, labels g (i, t) = {j} := by
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  rw [centers, (f.leaves hn).2.1, mem_singleton] at hj
  exact hj.symm ▸ (f.leaves hn).2.2

theorem free_center (hi : i ∈ S) {j : κ} (hj : j ∈ centers g i) :
    j ∉ D.biUnion (active g) := by
  intro hw
  obtain ⟨r, hr, hjr⟩ := mem_biUnion.mp hw
  obtain ⟨t, ht⟩ := h.center_label hi hj
  obtain ⟨a, b, f⟩ := h.edge r hr
  obtain ⟨u, hu⟩ := f.ends.2.2.2 j hjr
  have he := h.unique i (mem_union_right _ hi) r
    (mem_union_left _ (mem_union_left _ hr)) t u (ht.trans hu.symm)
  subst r
  have := h.edge_load hr
  have := h.star_load hi
  omega

theorem centers_in (X : Finset κ) :
    (∑ i ∈ S, #(centers g i ∩ X)) ≤ #(X \ D.biUnion (active g)) := by
  let F (i) := centers g i ∩ X
  have hd : (S : Set ι).PairwiseDisjoint F := by
    intro i hi r hr hn
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨t, ht⟩ := h.center_label hi (mem_inter.mp hj).1
    obtain ⟨u, hu⟩ := h.center_label hr (mem_inter.mp hj').1
    exact hn (h.unique i (mem_union_right _ hi) r (mem_union_right _ hr) t u (ht.trans hu.symm))
  change (∑ i ∈ S, #(F i)) ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hj
  exact mem_sdiff.mpr ⟨(mem_inter.mp hm).2, h.free_center hi (mem_inter.mp hm).1⟩

theorem outside_odd :
    #(D.biUnion (active g) \ oddRows g p) ≤
      (∑ i ∈ S, #(oddRows g i ∩ (D.biUnion (active g) \ oddRows g p))) +
        ∑ i ∈ E, siteLoad g i := by
  have hs : D.biUnion (active g) \ oddRows g p ⊆
      S.biUnion (fun i => oddRows g i ∩ (D.biUnion (active g) \ oddRows g p)) ∪
        E.biUnion (active g) := by
    intro j hj
    obtain ⟨hw, hp⟩ := mem_sdiff.mp hj
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hw
    obtain ⟨r, hr, h'⟩ := oddRows_repeated g h.commute
      (show j ∈ oddRows g i by rwa [h.edge_odd hi])
    rcases h.cover r with rfl | hr' | hr' | hr' | hr'
    · exact (hp h').elim
    · rw [h.edge_odd hr'] at h'
      exact (disjoint_left.mp (h.endpoints hr' hi hr) h' hm).elim
    · rw [h.tri_even hr'] at h'
      exact (notMem_empty _ h').elim
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r, hr', mem_inter.mpr ⟨h', hj⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨r, hr', oddRows_subset _ _ h'⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))

/-- At most the slack on the right is available for stars with
a center in the odd set, or a leaf missing from its complement. -/
theorem star_budget :
    2 * #D + (∑ i ∈ S, #(centers g i ∩ oddRows g p)) ≤
      #(oddRows g p) + (∑ i ∈ S, #(oddRows g i ∩ (D.biUnion (active g) \ oddRows g p))) +
        ∑ i ∈ E, siteLoad g i := by
  have hc := h.centers_in (oddRows g p)
  have hh := h.outside_odd
  have hd := h.endpoint_count
  have he := card_sdiff_add_card_inter (D.biUnion (active g)) (oddRows g p)
  have ht := card_sdiff_add_card_inter (oddRows g p) (D.biUnion (active g))
  rw [inter_comm] at ht
  omega

theorem outside_bound :
    #(D.biUnion (active g) \ oddRows g p) ≤ 2 * #S + ∑ i ∈ E, siteLoad g i := by
  have hh := h.outside_odd
  have hl : (∑ i ∈ S, #(oddRows g i ∩ (D.biUnion (active g) \ oddRows g p))) ≤
      ∑ _ ∈ S, 2 := by
    refine sum_le_sum fun i hi => (card_le_card inter_subset_left).trans ?_
    obtain ⟨a, b, c, hn, f⟩ := h.star i hi
    rw [(f.leaves hn).1, card_pair hn]
  rw [sum_const, smul_eq_mul] at hl
  omega

theorem peak_odd_bound :
    2 * #D ≤ #(oddRows g p) + 2 * #S + ∑ i ∈ E, siteLoad g i := by
  have := h.outside_bound
  have := h.endpoint_count
  have := card_le_card_sdiff_add_card (s := D.biUnion (active g)) (t := oddRows g p)
  omega

end SitePartition

end Symp.Checks.Corners
