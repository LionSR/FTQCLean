/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.Regular

/-!
# Matchings avoiding prescribed vertices in a dense board

If at most `d` cells in any row or column are missing, deleting
equally many rows and columns leaves a perfect matching provided
the remaining side length is at least `2d`. This elementary form
of Hall's theorem also handles an empty remaining board.
-/

open Finset

namespace BipartiteEdgeColoring

variable {L R : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]

private theorem dense_hall {d : ℕ} (P : Finset (L × R)) (X : Finset L) (Y : Finset R)
    (he : #X = #Y) (hd : 2 * d ≤ #X)
    (hl : ∀ x, Fintype.card R ≤ degL P x + d)
    (hr : ∀ y, Fintype.card L ≤ degR P y + d) :
    ∃ f : ↥X → R, Function.Injective f ∧ ∀ x, f x ∈ Y ∧ (x.val, f x) ∈ P := by
  let S (x : ↥X) := Y.filter fun y => (x.val, y) ∈ P
  have hall (J : Finset ↥X) : #J ≤ #(J.biUnion S) := by
    rcases J.eq_empty_or_nonempty with hh | ⟨x, hx⟩
    · simp [hh]
    by_cases hs : #J + d ≤ #Y
    · let N := univ.filter fun y => (x.val, y) ∈ P
      have hm : N ⊆ S x ∪ Yᶜ := by
        intro y hy
        by_cases h : y ∈ Y
        · exact mem_union_left _ (mem_filter.mpr ⟨h, (mem_filter.mp hy).2⟩)
        exact mem_union_right _ (mem_compl.mpr h)
      have hv : Fintype.card R ≤ #N + d := by simpa only [degL_count] using hl x.val
      have hu := (card_le_card hm).trans (card_union_le _ _)
      rw [card_compl] at hu
      have := card_le_univ Y
      exact le_trans (by omega : #J ≤ #(S x)) (card_le_card (subset_biUnion_of_mem S hx))
    have hsub : Y ⊆ J.biUnion S := by
      intro y hy
      by_contra hn
      let N := univ.filter fun x => (x, y) ∈ P
      have hdis : Disjoint (J.image Subtype.val) N := by
        apply disjoint_left.mpr
        intro i hi hn'
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        exact hn (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hy, (mem_filter.mp hn').2⟩⟩)
      have hu := card_le_univ (J.image Subtype.val ∪ N)
      rw [card_union_of_disjoint hdis, card_image_of_injective _ Subtype.val_injective] at hu
      have hv : Fintype.card L ≤ #N + d := by simpa only [degR_count] using hr y
      omega
    have hu := card_le_univ J
    rw [Fintype.card_coe, he] at hu
    exact hu.trans (card_le_card hsub)
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective S).mp hall
  exact ⟨f, hi, fun i => mem_filter.mp (hf i)⟩

private theorem graph_count {I : Type*} [Fintype I] (g : I → L) (h : Function.Injective g)
    (X : Finset L) (he : univ.image g = Xᶜ) (x : L) :
    #(univ.filter fun i => g i = x) + (if x ∈ X then 1 else 0) = 1 := by
  have hh := congrArg (fun s : Finset L => #(s.filter (· = x))) he
  rw [filter_image, card_image_of_injective _ h, filter_eq'] at hh
  rw [hh]
  by_cases hx : x ∈ X <;> simp [hx]

/-- Produce an actual matching on all rows and columns outside
the two prescribed exceptional sets. -/
theorem avoid_matching {n d : ℕ} (P : Finset (L × R)) (A : Finset L) (B : Finset R)
    (hL : Fintype.card L = n) (hR : Fintype.card R = n) (he : #A = #B)
    (hd : #A + 2 * d ≤ n) (hl : ∀ x, n ≤ degL P x + d) (hr : ∀ y, n ≤ degR P y + d) :
    ∃ T ⊆ P, (∀ x, degL T x + (if x ∈ A then 1 else 0) = 1) ∧
      ∀ y, degR T y + (if y ∈ B then 1 else 0) = 1 := by
  have hc : #Aᶜ = #Bᶜ := by rw [card_compl, card_compl, hL, hR, he]
  obtain ⟨f, hi, hf⟩ := dense_hall (d := d) P Aᶜ Bᶜ hc (by rw [card_compl, hL]; omega)
    (fun x => hR.le.trans (hl x)) (fun y => hL.le.trans (hr y))
  let g := fun i : ↥Aᶜ => (i.val, f i)
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  refine ⟨univ.image g, image_subset_iff.mpr fun i _ => (hf i).2, ?_, ?_⟩
  · intro x
    rw [degL, filter_image, card_image_of_injective _ hg]
    apply graph_count (fun i : ↥Aᶜ => i.val) Subtype.val_injective
    ext i
    simp
  intro y
  rw [degR, filter_image, card_image_of_injective _ hg]
  apply graph_count f hi
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => (hf i).1) ?_
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe, hc]

end BipartiteEdgeColoring
