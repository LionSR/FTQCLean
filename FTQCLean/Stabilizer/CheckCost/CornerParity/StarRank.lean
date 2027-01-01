/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Occupied
import FTQCLean.Stabilizer.CheckCost.Corners.VisibleCorners

/-!
# Counting the dimensions spent on stars

Adjoin one representative for each occupied singleton label.
This spans both axes at every one- or two-incidence site of an
optimal presentation and at least one axis per star. Adjoining
one more vector per star therefore suffices for the entire
subspace supported on the union.
-/

open Finset Module Symp Symp.Checks Symp.Checks.Corners

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : κ → Symp ι F2)

def lowSites := light g 2 ∪ stars g

theorem low_count : #(lowSites g) = #(light g 2) + #(stars g) :=
  card_union_of_disjoint (light_disjoint_stars g)

theorem light_low : light g 1 ⊆ lowSites g := fun i hi =>
  mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by decide : 1 ≤ 2)⟩)

end Symp.Checks.Corners

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι}

theorem IsGeneratedBy.positive_two (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (i : ι)
    (hl : siteLoad (fun j => (M j).toSymp) i = 2) (t : Fin 3) :
    1 ≤ #(labels (fun j => (M j).toSymp) (i, t)) := by
  by_contra! hn
  have hx : letter (i, t) ∈ S.hat := by
    apply distGE_iff_symp.mp hd _ _ (by rw [weight_letter]; decide)
    rw [hm.hat_eq, mem_dual_iff, readout_letter]
    have hz : #(labels (fun j => (M j).toSymp) (i, t)) = 0 := by omega
    exact hammingNorm_eq_zero.mp hz
  have := (mem_filter.mp (hf i t hx)).2
  omega

omit [Fintype ι] in
private theorem two_axes {V : Submodule F2 (Symp ι F2)} {i : ι} {t : Fin 3}
    (ht : letter (i, t) ∈ V) (he : letter (i, if t = 0 then 1 else 0) ∈ V) :
    letter (i, 0) ∈ V ∧ letter (i, 1) ∈ V := by
  rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
  · exact ⟨ht, he⟩
  · exact ⟨he, ht⟩
  have hh := V.sub_mem ht (show letter (i, 0) ∈ V from he)
  rw [← letter_third, add_sub_cancel_left] at hh
  exact ⟨he, hh⟩

/-- Two simultaneous bounds, one tracking the number of
different rows occupied by the sites of degree at most two,
and one charging a dimension per star. -/
theorem IsGeneratedBy.star_rank [DecidableEq κ] (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) :
    let g := fun j => (M j).toSymp
    finrank F2 (S.hat.map (comap (fun i : ↥((lowSites g)ᶜ) => i.val))) +
        2 * #(light g 2) + #(stars g) ≤
      S.rank + min (Fintype.card κ) (#(occupied g) + #(stars g)) := by
  intro g
  have ht (i : ↥(stars g)) : ∃ t, #(labels g (i.val, t)) ≤ 1 :=
    (mem_filter.mp i.property).2.2
  choose t ht using ht
  let W := univ.biUnion (fun i : ↥(stars g) => labels g (i.val, t i))
  let T := occupied g ∪ W
  have hw : #W ≤ #(stars g) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (g := fun _ => 1) fun i _ => ht i).trans_eq (by simp)
  have hT : #T ≤ min (Fintype.card κ) (#(occupied g) + #(stars g)) :=
    le_min (card_le_univ _) ((card_union_le _ _).trans (Nat.add_le_add_left hw _))
  obtain ⟨V, hs, hv, hp⟩ := hm.light_space_on hd T
  let a (i : ↥(stars g)) := letter (i.val, if t i = 0 then 1 else 0)
  let A := Submodule.span F2 (Set.range a)
  have hA : finrank F2 A ≤ #(stars g) := by
    rw [← Fintype.card_coe (stars g)]
    exact finrank_range_le_card _
  have hu : supported (lowSites g : Set ι) ≤ V ⊔ A := by
    apply supported_le_of_axes
    intro i hi
    rcases mem_union.mp hi with h | h
    · have ht' (z) (hz : #(labels g (i, z)) ≤ 1) : letter (i, z) ∈ V ⊔ A := by
        apply (le_sup_left : V ≤ V ⊔ A)
        apply hp _ hz
        intro j hj
        exact mem_union_left _ (mem_biUnion.mpr ⟨i, h, label_active g i z hj⟩)
      exact hm.light_axes_at hd i ht' (mem_filter.mp h).2 (hf i)
    let j : ↥(stars g) := ⟨i, h⟩
    apply two_axes (t := t j)
    · apply (le_sup_left : V ≤ V ⊔ A)
      apply hp _ (ht j)
      intro k hk
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hk⟩)
    apply (le_sup_right : A ≤ V ⊔ A)
    exact Submodule.subset_span (Set.mem_range_self j)
  have hr := rank_off_supported (lowSites g) (hs.trans le_sup_left) hu
  rw [low_count] at hr
  have := Submodule.finrank_sup_add_finrank_inf_eq V A
  omega

end StabCode
