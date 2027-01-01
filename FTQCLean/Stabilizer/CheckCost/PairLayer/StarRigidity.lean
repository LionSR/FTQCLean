/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerDegree

/-!
# Equality in the star bound forces a one-site check

The maximum pair count at `6n-4` addresses cannot be explained by
a nontrivial interaction with a logical site. A short check must
exist. Two independent short checks would violate the local
packing bound. Each bit in the support of a short check therefore
gives an information set by itself. Counting the incidence at two
different sites shows that even saving over half the possible
star count forces a one-site check.
-/

open Finset Symp QCode Module

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {A G : Finset (Finset ι)} {i : ι} {t : ℕ}

/-- Too many labels in a prescribed patch force a short check
supported inside that very patch. -/
theorem CorrectsFamily.collision (h : S.CorrectsFamily G)
    (ht : G ⊆ X.supportBall t) (hl : 2 ^ S.rank < labelCount G) :
    ∃ z ∈ S.hat, z ≠ 0 ∧ weight z ≤ 2 * t ∧ z.support ⊆ X := by
  have hn : ¬SeparatesLabels S.hat G := by
    intro hp
    apply hl.not_ge
    simpa only [labelCount_eq, rank, F2, ZMod.card] using hp.packing
  unfold SeparatesLabels at hn
  push Not at hn
  obtain ⟨v, hv, w, hw, he, hh⟩ := hn
  refine ⟨v - w, h.separates _ hv _ hw he, sub_ne_zero.mpr hh, ?_, ?_⟩
  · have h₁ : weight v ≤ t := (mem_supportBall.mp (ht hv)).2
    have h₂ : weight w ≤ t := (mem_supportBall.mp (ht hw)).2
    have := weight_add_le v (-w)
    rw [← sub_eq_add_neg, weight_neg] at this
    omega
  have hi := support_add_subset v (-w)
  rw [← sub_eq_add_neg, support_neg] at hi
  exact hi.trans (union_subset (mem_supportBall.mp (ht hv)).1 (mem_supportBall.mp (ht hw)).1)

/-- A nonzero bit in the unique short-check direction suffices
to separate all labels with the complementary bit value. -/
theorem CorrectsFamily.pivot_at (h : S.CorrectsFamily G) (ht : ∀ U ∈ G, #U ≤ 2)
    (hk : finrank F2 (shortSpan S.hat 4) ≤ 1) {z : Symp ι F2}
    (hz : z ∈ shortSpan S.hat 4) {e : ι ⊕ ι} (he : z e ≠ 0) :
    labelCount G ≤ 2 ^ S.rank + #{v : Symp ι F2 | v.support ∈ G ∧ v e ≠ 0} := by
  let L := shortSpan S.hat 4
  let K := LinearMap.ker (LinearMap.proj e : Symp ι F2 →ₗ[F2] F2)
  have hl : L ⊓ K < L := by
    apply lt_of_le_not_ge inf_le_left
    exact fun hh => he (LinearMap.mem_ker.mp (hh hz).2)
  have hx : L ⊓ K = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      ((Submodule.finrank_lt_finrank_of_lt hl).trans_le hk))
  let D := univ.filter fun v : Symp ι F2 => v.support ∈ G
  have hh : #(D.filter fun v => ¬v e ≠ 0) ≤ 2 ^ S.rank := by
    refine (packing_of_labels (U := S.hat) ?_).trans (by simp [rank, F2])
    intro v hv w hw hd
    obtain ⟨hv, he⟩ := mem_filter.mp hv
    obtain ⟨hw, hf⟩ := mem_filter.mp hw
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    have hwv : weight (v - w) ≤ 4 := by
      have h₁ : weight v ≤ 2 := ht _ hv'
      have h₂ : weight w ≤ 2 := ht _ hw'
      have := weight_add_le v (-w)
      rw [← sub_eq_add_neg, weight_neg] at this
      omega
    have hm : v - w ∈ L ⊓ K := by
      refine ⟨mem_shortSpan (h.separates _ hv' _ hw' hd) hwv, ?_⟩
      apply LinearMap.mem_ker.mpr
      change v e - w e = 0
      rw [not_not.mp he, not_not.mp hf, sub_zero]
    rw [hx, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  rw [labelCount_eq, ← filter_filter]
  have := card_filter_add_card_filter_not (s := D) (fun v => v e ≠ 0)
  change #D ≤ _ + #(D.filter fun v => v e ≠ 0)
  omega

theorem CorrectsFamily.site_degree (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hl : 18 ≤ #X)
    (hr : 2 ^ S.rank < 4 * (1 + 3 * (#X - 8))) {z : Symp ι F2}
    (hz : z ∈ S.hat) (hw : weight z ≤ 4) (hi : i ∈ z.support) :
    1 + 3 * #X + 9 * #A ≤ 2 ^ S.rank + 2 * (1 + 3 * #(A.filter (i ∈ ·))) := by
  have hs : X.supportBall 1 ∪ A ⊆ X.supportBall 2 := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  have hv : labelCount (X.supportBall 1) = 1 + 3 * #X := by
    rw [labelCount_ball]; simp [volume, sum_range_succ]
  have hx (e : ι ⊕ ι) (he : z e ≠ 0) :=
    (h.pivot_at (fun _ hu => (mem_supportBall.mp (hs hu)).2) (h.short_one hl hr)
      (mem_shortSpan hz hw) he).trans (Nat.add_le_add_left (pair_bit ha e) _)
  rw [show (9 : ℕ) = 3 ^ (1 + 1) by rfl, mul_comm _ #A, ← hv, ← labelCount_add ha]
  rcases mem_support.mp hi with hi | hi
  · exact hx (.inl i) hi
  exact hx (.inr i) hi

omit [Fintype ι] in
private theorem degree_add {j : ι} (hij : i ≠ j) (ha : A ⊆ X.powersetCard 2) :
    #(A.filter (i ∈ ·)) + #(A.filter (j ∈ ·)) ≤ #A + 1 := by
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
  apply card_le_one.mpr
  have he (U) (hu : U ∈ A.filter (i ∈ ·) ∩ A.filter (j ∈ ·)) : U = {i, j} := by
    obtain ⟨hu, hv⟩ := mem_inter.mp hu
    obtain ⟨hU, hi⟩ := mem_filter.mp hu
    exact (eq_of_subset_of_card_le (insert_subset hi
       (singleton_subset_iff.mpr (mem_filter.mp hv).2))
      (by rw [(mem_powersetCard.mp (ha hU)).2, card_pair hij])).symm
  exact fun u hu v hv => (he u hu).trans (he v hv).symm

/-- A numerical criterion forcing a one-site check even when
some singleton faults may be sacrificed. -/
theorem CorrectsFamily.force_site (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hl : 18 ≤ #X)
    (hr : 2 ^ S.rank < 4 * (1 + 3 * (#X - 8)))
    (hm : 2 ^ S.rank + 4 < 3 * #X + 6 * #A) :
    ∃ z ∈ S.hat, weight z = 1 := by
  have ht : X.supportBall 1 ∪ A ⊆ X.supportBall 2 := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  have hv : labelCount (X.supportBall 1) = 1 + 3 * #X := by
    rw [labelCount_ball]; simp [volume, sum_range_succ]
  obtain ⟨z, hz, hn, hw, _⟩ := h.collision ht (by rw [labelCount_add ha, hv]; omega)
  refine ⟨z, hz, le_antisymm ?_ (card_pos.mpr (ne_empty_iff_nonempty.mp
    (mt support_eq_empty.mp hn)))⟩
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have h₁ := h.site_degree ha hl hr hz hw hi
  have h₂ := h.site_degree ha hl hr hz hw hj
  have := degree_add hne ha
  omega

/-- **Rigidity.** Any optimal graph is a star with a one-site
stabilizer at its center. -/
theorem CorrectsFamily.star_rigidity (h : S.CorrectsFamily (univ.supportBall 1 ∪ A))
    (ha : A ⊆ (univ : Finset ι).powersetCard 2) (hn : 18 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) (hb : Fintype.card ι - 1 ≤ #A) :
    ∃ i, A = starLayer i 1 ∧ ∃ z ∈ S.hat, z.support = {i} := by
  have hl : 18 ≤ #(univ : Finset ι) := by simpa
  have hh : 2 ^ S.rank < 4 * (1 + 3 * (#(univ : Finset ι) - 8)) := by rw [card_univ]; omega
  obtain ⟨z, hz, hw⟩ := h.force_site ha hl hh (by rw [card_univ]; omega)
  obtain ⟨i, hi⟩ := card_eq_one.mp hw
  have hx := h.site_degree ha hl hh hz (by omega) (i := i) (by rw [hi]; simp)
  rw [card_univ] at hx
  have he : A.filter (i ∈ ·) = A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨i, eq_of_subset_of_card_le ?_ ((starLayer_card _ _).le.trans ?_), z, hz, hi⟩
  · nth_rw 1 [← he]
    exact filter_subset_filter _ ha
  simpa using hb

/-- For blocks with no one-site stabilizers, a factor of two
in the maximum additional coverage is lost at the star price. -/
theorem LayerBudget.without_fixed {b : ℕ} (h : S.LayerBudget 1 b)
    (hn : 18 ≤ Fintype.card ι) (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι)
    (hf : ∀ z ∈ S.hat, weight z ≠ 1) : 2 * b ≤ Fintype.card ι := by
  obtain ⟨A, ha, hb, hg⟩ := h
  by_contra! h
  obtain ⟨z, hz, he⟩ := hg.force_site ha (by simpa)
    (by rw [card_univ]; omega) (by rw [card_univ]; omega)
  exact hf _ hz he

end StabCode
