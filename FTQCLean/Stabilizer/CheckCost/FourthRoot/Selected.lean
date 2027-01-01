/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Balance

/-!
# Stars whose edges can be counted alongside the peak

Take stars with all three vertices off the peak's odd set and
both leaves among the endpoints of single edges. Their centers
are outside that endpoint set and distinct. Consequently all
these edges are different, and none occurs at the peak.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

/-- Stars with a free center and two occupied leaves, all
outside the odd set at `p`. -/
def selected (g : κ → Symp ι F2) (p : ι) (D S : Finset ι) :=
  S.filter fun i => centers g i ∩ oddRows g p = ∅ ∧
    oddRows g i ⊆ D.biUnion (active g) \ oddRows g p

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

theorem unselected_bound :
    2 * #D + #(S \ selected g p D S) ≤ #(oddRows g p) + 2 * #S +
      ∑ i ∈ E, siteLoad g i := by
  let Y := D.biUnion (active g) \ oddRows g p
  have hc (i) (hi : i ∈ S) :
      #(oddRows g i ∩ Y) + (if i ∈ S \ selected g p D S then 1 else 0) ≤
        2 + #(centers g i ∩ oddRows g p) := by
    have ho : #(oddRows g i) = 2 := by
      obtain ⟨a, b, c, hn, f⟩ := h.star i hi
      rw [(f.leaves hn).1, card_pair hn]
    have hv : #(oddRows g i ∩ Y) ≤ #(oddRows g i) := card_le_card inter_subset_left
    split
    · rename_i hn
      by_contra! hh
      have hq := eq_of_subset_of_card_le
        (show oddRows g i ∩ Y ⊆ oddRows g i from inter_subset_left) (by omega)
      have hu : oddRows g i ⊆ Y := hq ▸ inter_subset_right
      exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨hi, card_eq_zero.mp (by omega), hu⟩)
    omega
  have hh := sum_le_sum hc
  have hv : S \ selected g p D S ⊆ S := sdiff_subset
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, filter_mem_eq_inter,
    inter_eq_right.mpr hv, sum_const, smul_eq_mul] at hh
  unfold Y at hh
  have := h.star_budget
  omega

private theorem selected_pair (hi : i ∈ selected g p D S) {j k : κ} (he : cross g i j k ≠ 0) :
    let W := D.biUnion (active g)
    let X := oddRows g p
    j ∉ X ∧ k ∉ X ∧
      ((j ∈ centers g i ∧ j ∉ W ∧ k ∈ W) ∨ (k ∈ centers g i ∧ k ∉ W ∧ j ∈ W)) := by
  obtain ⟨hi, hc, hl⟩ := mem_filter.mp hi
  have step {x y : κ} (hx : x ∈ centers g i) (hy : y ∈ oddRows g i) :
      x ∉ oddRows g p ∧ y ∉ oddRows g p ∧ x ∉ D.biUnion (active g) ∧ y ∈ D.biUnion (active g) := by
    have ht : x ∉ oddRows g p := fun h' => by
      have : x ∈ centers g i ∩ oddRows g p := mem_inter.mpr ⟨hx, h'⟩
      rw [hc] at this
      exact notMem_empty _ this
    exact ⟨ht, (mem_sdiff.mp (hl hy)).2, h.free_center hi hx, (mem_sdiff.mp (hl hy)).1⟩
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  obtain ⟨hl', hc', _⟩ := f.leaves hn
  have hj := cross_active he
  have hk := mem_opponents.mpr he
  rw [f.cover, union_empty, mem_union] at hj
  rcases hj with hj | hj
  · rw [f.oppA _ hj, union_empty] at hk
    have hj' : j ∈ centers g i := by rwa [centers, hc']
    obtain ⟨hx, hy, hu⟩ := step hj' (show k ∈ oddRows g i by rwa [hl'])
    exact ⟨hx, hy, Or.inl ⟨hj', hu⟩⟩
  rw [f.oppB _ hj, union_empty] at hk
  have hk' : k ∈ centers g i := by rwa [centers, hc']
  obtain ⟨hx, hy, hu⟩ := step hk' (show j ∈ oddRows g i by rwa [hl'])
  exact ⟨hy, hx, Or.inr ⟨hk', hu⟩⟩

theorem selected_simple (f : Frame g p A B C) (hx : oddRows g p = A ∪ B) :
    SimplePairs g (insert p (selected g p D S)) := by
  have off {r : ι} {j k : κ} (hr : r ∈ selected g p D S)
      (he : cross g r j k ≠ 0) (hp : cross g p j k ≠ 0) : False := by
    obtain ⟨hj, hk, _⟩ := h.selected_pair hr he
    have ha := cross_active hp
    rw [hx] at hj hk
    rw [f.cover, mem_union] at ha
    have hb := mem_opponents.mpr hp
    rw [f.oppC j (ha.resolve_left hj)] at hb
    exact hk hb
  intro i hi r hr j k he hd
  rcases mem_insert.mp hi with rfl | hi
  · rcases mem_insert.mp hr with rfl | hr
    · rfl
    exact (off hr hd he).elim
  rcases mem_insert.mp hr with rfl | hr
  · exact (off hi he hd).elim
  have hs (x : κ) (h₁ : x ∈ centers g i) (h₂ : x ∈ centers g r) : i = r := by
    have hi' := (mem_filter.mp hi).1
    have hr' := (mem_filter.mp hr).1
    obtain ⟨t, ht⟩ := h.center_label hi' h₁
    obtain ⟨u, hu⟩ := h.center_label hr' h₂
    exact h.unique _ (mem_union_right _ hi') _ (mem_union_right _ hr') t u (ht.trans hu.symm)
  rcases (h.selected_pair hi he).2.2 with h₁ | h₁ <;>
    rcases (h.selected_pair hr hd).2.2 with h₂ | h₂
  · exact hs _ h₁.1 h₂.1
  · exact (h₁.2.1 h₂.2.2).elim
  · exact (h₁.2.1 h₂.2.2).elim
  exact hs _ h₁.1 h₂.1

end SitePartition

end Symp.Checks.Corners
