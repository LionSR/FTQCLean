/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Stars
import FTQCLean.Stabilizer.CheckCost.CornerParity.StarRank

/-!
# Common neighbors supporting two visible pairs

Two rows at the peak share a whole class of opponents. Remove
all exceptional rows and star centers. Each of the two rows
can consume a singleton label at most once, excluding at most
three more rows each. Every remaining common opponent meets
both rows again on triangles, away from the low sites.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

private theorem common {j k : κ} (hj : j ∈ active g p) (hk : k ∈ active g p) :
    narrow g p ≤ #(opponents g p j ∩ opponents g p k) := by
  have f := Frame.xyz g p
  have h {A B C} (r : Frame g p A B C) (hx : j ∈ A) :
      narrow g p ≤ #(opponents g p j ∩ opponents g p k) := by
    rw [r.cover, mem_union, mem_union] at hk
    rw [r.oppA j hx]
    rcases hk with (hk | hk) | hk
    · rw [r.oppA k hk, inter_self]
      exact r.rotate.min_le.trans (card_le_card subset_union_left)
    · rw [r.oppB k hk]
      exact r.rotate.rotate.min_le.trans
        (card_le_card (subset_inter subset_union_right subset_union_right))
    rw [r.oppC k hk]
    exact r.rotate.min_le.trans (card_le_card (subset_inter subset_union_left subset_union_right))
  rw [f.cover, mem_union, mem_union] at hj
  exact hj.elim (fun e => e.elim (h f) (h f.rotate)) (h f.rotate.rotate)

namespace SitePartition

variable (h : SitePartition g p D T S E) {j k u : κ}

private def used (g : κ → Symp ι F2) (D S : Finset ι) (j : κ) :=
  ((D ∪ S).filter fun i => ∃ t, labels g (i, t) = {j}).biUnion (active g)

include h

private theorem used_le (j : κ) : #(used g D S j) ≤ 3 := by
  let V := (D ∪ S).filter fun i => ∃ t, labels g (i, t) = {j}
  have hv : V ⊆ D ∪ T ∪ S := (filter_subset _ _).trans (union_subset_union
    subset_union_left (Subset.refl _))
  have hm : #V ≤ 1 := by
    refine card_le_one.mpr fun i hi r hr => ?_
    obtain ⟨t, ht⟩ := (mem_filter.mp hi).2
    obtain ⟨s, hs⟩ := (mem_filter.mp hr).2
    exact h.unique i (hv hi) r (hv hr) t s (ht.trans hs.symm)
  have hl : ∑ i ∈ V, #(active g i) ≤ ∑ _ ∈ V, 3 := by
    apply sum_le_sum
    intro i hi
    change siteLoad g i ≤ 3
    rcases mem_union.mp (mem_filter.mp hi).1 with hi | hi
    · rw [h.edge_load hi]; decide
    exact (h.star_load hi).le
  rw [sum_const, smul_eq_mul] at hl
  exact (card_biUnion_le (s := V) (t := active g)).trans (by omega)

private theorem centers_le : #(S.biUnion (centers g)) ≤ #S := by
  have hh : ∑ i ∈ S, #(centers g i) ≤ ∑ _ ∈ S, 1 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a, b, c, hn, f⟩ := h.star i hi
    rw [centers, (f.leaves hn).2.1, card_singleton]
  exact card_biUnion_le.trans (by simpa using hh)

private theorem visible (hi : i ∈ T) : i ∈ (lowSites g)ᶜ := by
  obtain ⟨a, b, c, f⟩ := h.tri i hi
  apply mem_compl.mpr
  intro hv
  rcases mem_union.mp hv with hv | hv
  · have := (mem_filter.mp hv).2
    have := h.tri_load hi
    omega
  obtain ⟨t, ht⟩ := (mem_filter.mp hv).2.2
  have hh : #(labels g (i, t)) = 2 := by
    obtain ⟨r, hr⟩ := f.labA
    obtain ⟨s, hs⟩ := f.labB
    obtain ⟨v, hv⟩ := f.labC
    have hab : a ≠ b := by simpa using f.ab
    have hac : a ≠ c := by simpa using f.ac
    have hbc : b ≠ c := by simpa using f.bc
    have he : r ≠ s := by
      rintro rfl
      have hx : a ∈ labels g (i, r) := by simp [hs]
      simp [hr, hab, hac] at hx
    have he' : r ≠ v := by
      rintro rfl
      have hx : a ∈ labels g (i, r) := by simp [hv]
      simp [hr, hab, hac] at hx
    have he'' : s ≠ v := by
      rintro rfl
      have hx : b ∈ labels g (i, s) := by simp [hv]
      simp [hs, Ne.symm hab, hbc] at hx
    rcases (show t = r ∨ t = s ∨ t = v by omega) with rfl | rfl | rfl
    · rw [hr, card_union_of_disjoint f.bc]; simp
    · rw [hs, card_union_of_disjoint f.ac]; simp
    rw [hv, card_union_of_disjoint f.ab]; simp
  omega

private theorem again (ho : u ∈ opponents g p j) (he : u ∉ E.biUnion (active g))
    (hs : u ∉ S.biUnion (centers g)) (hj : u ∉ used g D S j) :
    ∃ i ∈ (lowSites g)ᶜ, ∃ t, labels g (i, t) = {j, u} := by
  obtain ⟨i, hi, hx⟩ := another g h.commute (mem_opponents.mp ho)
  have hu : u ∈ active g i := cross_active ((cross_comm g i j u) ▸ hx)
  have hm := cross_active hx
  rcases h.cover i with hh | hd | ht | hv | hf
  · exact (hi hh).elim
  · obtain ⟨a, b, f⟩ := h.edge i hd
    exact (hj (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_union_left _ hd,
      f.ends.2.2.2 j hm⟩, hu⟩)).elim
  · obtain ⟨a, b, c, f⟩ := h.tri i ht
    exact ⟨i, h.visible ht, f.pair_of_small (by simp) (by simp) (by simp) hx⟩
  · obtain ⟨a, b, c, hn, f⟩ := h.star i hv
    rw [f.cover, union_empty, mem_union] at hm
    rcases hm with hm | hm
    · have hc : j ∈ centers g i := by rwa [centers, (f.leaves hn).2.1]
      exact (hj (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_union_right _ hv,
        h.center_label hv hc⟩, hu⟩)).elim
    have hc := mem_opponents.mpr hx
    rw [f.oppB _ hm, union_empty] at hc
    exact (hs (mem_biUnion.mpr ⟨i, hv, by rwa [centers, (f.leaves hn).2.1]⟩)).elim
  exact (he (mem_biUnion.mpr ⟨i, hf, hu⟩)).elim

/-- The same check `u` appears with `j` and with `k`
in two labels visible off the low sites. -/
theorem common_pairs (hj : j ∈ active g p) (hk : k ∈ active g p)
    (hh : #S + (∑ i ∈ E, siteLoad g i) + 6 < narrow g p) :
    ∃ u, (∃ i ∈ (lowSites g)ᶜ, ∃ t, labels g (i, t) = {j, u}) ∧
      (∃ i ∈ (lowSites g)ᶜ, ∃ t, labels g (i, t) = {k, u}) := by
  let V := E.biUnion (active g) ∪ S.biUnion (centers g) ∪ used g D S j ∪ used g D S k
  have hv : #V < narrow g p := by
    have he : #(E.biUnion (active g)) ≤ ∑ i ∈ E, siteLoad g i := card_biUnion_le
    have := h.centers_le
    have := h.used_le j
    have := h.used_le k
    unfold V
    apply lt_of_le_of_lt (card_union_le _ _)
    have := card_union_le (E.biUnion (active g) ∪ S.biUnion (centers g)) (used g D S j)
    have := card_union_le (E.biUnion (active g)) (S.biUnion (centers g))
    omega
  obtain ⟨u, hu, he⟩ := not_subset.mp (fun h' => hv.not_ge ((common hj hk).trans (card_le_card h')))
  obtain ⟨hu, hu'⟩ := mem_inter.mp hu
  simp only [V, mem_union, not_or] at he
  exact ⟨u, h.again hu he.1.1.1 he.1.1.2 he.1.2, h.again hu' he.1.1.1 he.1.1.2 he.2⟩

end SitePartition

end Symp.Checks.Corners
