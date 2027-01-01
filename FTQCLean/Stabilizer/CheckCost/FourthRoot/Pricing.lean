/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Colors
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Selected

/-!
# Three inequalities for the ordering of the peak classes

The odd classes have sizes different from the third. If both
are larger, use the matching weights with selected stars. If
both are smaller, use the cut weights and the bound on endpoints
outside the odd set. If the third class is in the middle, the
largest class differs from the smallest by at least two.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

open WeightTest

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

private theorem selected_weight (hx : oddRows g p = A ∪ B) (hi : i ∈ selected g p D S) :
    score g (matching.weight (color A B (D.biUnion (active g)))) i = 8 := by
  let W := D.biUnion (active g)
  obtain ⟨hi, hc, hl⟩ := mem_filter.mp hi
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  obtain ⟨hl', hc', _⟩ := f.leaves hn
  have ha : a ∉ W := h.free_center hi (by rw [centers, hc']; simp)
  have ha' : a ∉ A ∪ B := by
    intro he
    have h' : a ∈ centers g i ∩ oddRows g p := by simp [centers, hc', hx, he]
    rw [hc] at h'
    exact notMem_empty _ h'
  have h3 : color A B W a = 3 := by
    simp only [mem_union, not_or] at ha'
    simp [color, ha'.1, ha'.2, ha]
  have h2 (j) (hj : j ∈ oddRows g i) : color A B W j = 2 := by
    obtain ⟨hw, he⟩ := mem_sdiff.mp (hl hj)
    rw [hx, mem_union, not_or] at he
    simp [color, he.1, he.2, W, hw]
  rw [f.star_score hn (matching.symmetric _)]
  unfold WeightTest.weight
  rw [h3, h2 b (by simp [hl']), h2 c (by simp [hl'])]
  decide

/-- The matching test when the non-odd class is smallest. -/
theorem price_matching (f : Frame g p A B C) (hx : oddRows g p = A ∪ B)
    (ha : #C < #A) (hb : #C < #B) :
    588 * #D ≤ 294 * (#A + #B) + 420 * #S +
      (∑ i ∈ univ.erase p, penalty g i) ^ 2 + 468 * ∑ i ∈ E, siteLoad g i := by
  let W := D.biUnion (active g)
  let V := selected g p D S
  have hv : V ⊆ S := filter_subset _ _
  have hw : (∑ i ∈ V, score g (matching.weight (color A B W)) i) = (#V : ℤ) * 8 :=
    (sum_congr rfl fun _ hi => h.selected_weight hx hi).trans (by simp [V])
  have hh := h.test_on matching (color A B W) (h.selected_simple f hx) hv
  have hd := matching_potential A B W
  have hu := h.unselected_bound
  rw [hx, card_union_of_disjoint f.ab] at hu
  rw [f.matching_score, hw] at hh
  rw [card_union_of_disjoint f.ab, show #W = _ from h.endpoint_count] at hd
  have hl : (#A : ℤ) ≤ (#A : ℤ) * ((#B : ℤ) - #C) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have hr : (#B : ℤ) ≤ (#B : ℤ) * ((#A : ℤ) - #C) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have he := card_sdiff_add_card_eq_card hv
  apply Int.ofNat_le.mp
  have hu' := Int.ofNat_le.mpr hu
  have he' := congrArg (fun n : ℕ => (n : ℤ)) he
  push_cast at hd hu' he' ⊢
  linarith only [hh, hd, hu', he', hl, hr]

private theorem charge_cut (f : Frame g p A B C) :
    let W := D.biUnion (active g)
    42 * ((#A : ℤ) * ((#C : ℤ) - #B) + (#B : ℤ) * ((#C : ℤ) - #A)) +
      84 * (#D : ℤ) ≤
      126 * (#(W \ (A ∪ B)) : ℤ) + 168 * (#S : ℤ) +
      (∑ i ∈ univ.erase p, (penalty g i : ℤ)) ^ 2 +
      216 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  intro W
  have hh := h.test cut (color A B W)
  rw [f.cut_score, cut_potential, h.endpoint_count, Nat.cast_mul, Nat.cast_ofNat] at hh
  linarith only [hh]

/-- When the third class is largest, its cut is constrained by
the number of available leaves, even for inactive rows. -/
theorem price_largest (f : Frame g p A B C) (hx : oddRows g p = A ∪ B)
    (ha : #A < #C) (hb : #B < #C) :
    42 * (#A + #B) + 84 * #D ≤ 420 * #S +
      (∑ i ∈ univ.erase p, penalty g i) ^ 2 + 342 * ∑ i ∈ E, siteLoad g i := by
  have hl : (#A : ℤ) ≤ (#A : ℤ) * ((#C : ℤ) - #B) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have hr : (#B : ℤ) ≤ (#B : ℤ) * ((#C : ℤ) - #A) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have hu := Int.ofNat_le.mpr h.outside_bound
  rw [hx] at hu
  apply Int.ofNat_le.mp
  push_cast at hu ⊢
  linarith only [h.charge_cut f, hu, hl, hr]

/-- Three distinct sizes. The orientation here puts the largest
class last and the smallest one first. -/
theorem price_middle (f : Frame g p A B C) (ha : #A < #B) (hb : #B < #C) :
    378 * narrow g p + 84 * #D ≤ 126 * Fintype.card κ + 168 * #S +
      (∑ i ∈ univ.erase p, penalty g i) ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  let W := D.biUnion (active g)
  have hu : #(W \ (A ∪ B)) + #A + #B ≤ Fintype.card κ := by
    have hm := card_le_univ ((W \ (A ∪ B)) ∪ (A ∪ B))
    rw [card_union_of_disjoint sdiff_disjoint, card_union_of_disjoint f.ab] at hm
    omega
  have hl : (#A : ℤ) ≤ (#A : ℤ) * ((#C : ℤ) - #B) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have hr : (#B : ℤ) * 2 ≤ (#B : ℤ) * ((#C : ℤ) - #A) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  apply Int.ofNat_le.mp
  push_cast
  have h₁ := Int.ofNat_le.mpr hu
  have h₂ := Int.ofNat_le.mpr f.min_le
  have h₃ := Int.ofNat_le.mpr f.rotate.min_le
  push_cast at h₁
  linarith only [h.charge_cut f, h₁, h₂, h₃, hl, hr]

end SitePartition

end Symp.Checks.Corners
