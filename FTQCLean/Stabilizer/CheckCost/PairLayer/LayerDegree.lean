/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.StarLayer

/-!
# A degree-sensitive bound on extra correctable pairs

A new rigidity result at the star threshold. The number of
labels lost at a binary pivot is controlled by the degree of
its own site. At the extremal address count all the extra
pairs must pass through one site.
-/

open Finset Symp QCode Module

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Finset ι} {A : Finset (Finset ι)}

/-- The number of binary errors with the given component set
only depends on the degree at its own site. -/
theorem pair_bit (ha : A ⊆ X.powersetCard 2) (e : ι ⊕ ι) :
    #{v : Symp ι F2 | v.support ∈ X.supportBall 1 ∪ A ∧ v e ≠ 0} ≤
      2 * (1 + 3 * #(A.filter (Sum.elim id id e ∈ ·))) := by
  let i := Sum.elim id id e
  let D := A.filter (i ∈ ·)
  let Y := D.biUnion fun U => U.erase i
  have hs (U) (hu : U ∈ D) : #(U.erase i) = 1 := by
    obtain ⟨hv, he⟩ := mem_filter.mp hu
    rw [card_erase_of_mem he, (mem_powersetCard.mp (ha hv)).2]
  have hy : #Y ≤ #D := by
    simpa only [mul_one] using card_biUnion_le_card_mul D (fun U => U.erase i) 1
      (fun U hu => (hs U hu).le)
  refine le_trans (bit_volume_on e Y (t := 1) ?_) ?_
  · intro v hv
    obtain ⟨hv, he⟩ := (mem_filter.mp hv).2
    have hi : i ∈ v.support := by
      apply mem_support.mpr
      unfold i
      cases e with
      | inl j => exact .inl he
      | inr j => exact .inr he
    refine ⟨he, mem_supportBall.mpr ?_⟩
    rcases mem_union.mp hv with hv | hv
    · have hh : v.support.erase i = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem hi]
        have := (mem_supportBall.mp hv).2
        omega
      change v.support.erase i ⊆ Y ∧ #(v.support.erase i) ≤ 1
      simp [hh]
    have hw : v.support ∈ D := mem_filter.mpr ⟨hv, hi⟩
    exact ⟨fun _ hj => mem_biUnion.mpr ⟨_, hw, hj⟩, (hs _ hw).le⟩
  rw [show volume 1 #Y = 1 + 3 * #Y by simp [volume, sum_range_succ]]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _)

end Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {A : Finset (Finset ι)}

/-- At low rank, collisions can only occur along a single
binary dimension. The protected singles need not fill the block. -/
theorem CorrectsFamily.short_one (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (hl : 18 ≤ #X) (hr : 2 ^ S.rank < 4 * (1 + 3 * (#X - 8))) :
    finrank F2 (shortSpan S.hat 4) ≤ 1 := by
  have hh : S.CorrectsFamily (X.supportBall 1) :=
    fun U hu V hv => h U (mem_union_left _ hu) V (mem_union_left _ hv)
  have hd : IncidenceLE (X.supportBall 1) 3 := by simpa [volume] using incidence_ball X 0
  have hv : labelCount (X.supportBall 1) = 1 + 3 * #X := by
    rw [labelCount_ball]; simp [volume, sum_range_succ]
  by_contra! hn
  apply hr.not_ge
  apply hh.separates.short_price (fun _ hu => (mem_supportBall.mp hu).2) hd
    (k := 2) (w := 4) (L := 3) (v := 1 + 3 * (#X - 8)) hn (by omega)
  norm_num
  omega

/-- A short check can only save addresses in proportion to
the number of pairs touching its binary pivot. -/
theorem CorrectsFamily.degree (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hl : 18 ≤ #X)
    (hr : 2 ^ S.rank < 4 * (1 + 3 * (#X - 8))) :
    ∃ i, 1 + 3 * #X + 9 * #A ≤ 2 ^ S.rank + 2 * (1 + 3 * #(A.filter (i ∈ ·))) := by
  have hv : labelCount (X.supportBall 1) = 1 + 3 * #X := by
    rw [labelCount_ball]; simp [volume, sum_range_succ]
  have hk := h.short_one hl hr
  have hi : X.supportBall 1 ∪ A ⊆ X.supportBall 2 := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  obtain ⟨i, _, hm⟩ := exists_max_image univ (fun i => #(A.filter (i ∈ ·)))
    ((card_pos.mp (by omega : 0 < #X)).mono (subset_univ _))
  have hc (e : ι ⊕ ι) :
      #{v : Symp ι F2 | v.support ∈ X.supportBall 1 ∪ A ∧ v e ≠ 0} ≤
        2 * (1 + 3 * #(A.filter (i ∈ ·))) :=
    (pair_bit ha e).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (hm _ (mem_univ _))) _))
  have hx := h.separates.pivot_bound (t := 1)
    (fun _ hu => (mem_supportBall.mp (hi hu)).2) hc
  rw [labelCount_add ha, hv, mul_comm #A] at hx
  refine ⟨i, hx.trans (Nat.add_le_add_left ?_ _)⟩
  exact mul_le_of_le_one_left (by positivity) hk

/-- A graph attaining the maximum number of pairs at this
address count must be a complete star. -/
theorem CorrectsFamily.eq_star (h : S.CorrectsFamily (univ.supportBall 1 ∪ A))
    (ha : A ⊆ (univ : Finset ι).powersetCard 2) (hl : 18 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) (hb : Fintype.card ι - 1 ≤ #A) :
    ∃ i, A = starLayer i 1 := by
  obtain ⟨i, hi⟩ := h.degree ha (by simpa) (by rw [card_univ]; omega)
  rw [card_univ] at hi
  have hh := card_filter_le A (i ∈ ·)
  have he : A.filter (i ∈ ·) = A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨i, eq_of_subset_of_card_le ?_ ((starLayer_card _ _).le.trans ?_)⟩
  · nth_rw 1 [← he]
    exact filter_subset_filter _ ha
  simpa using hb

end StabCode
