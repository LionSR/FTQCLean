/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.UnitCut
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Selected

/-!
# Two cuts when the peak has three to five extra rows

Write `t` for the integer square root of the payload. Unless
one class has at least `t+3` rows or the peak has only `3t+3`
rows, the two odd classes must have the same size.
When the third class is larger, only
its single-edge endpoints are charged. When it is smaller,
split it according to endpoint membership so that the selected
stars cross twice while its two rectangles cancel.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i p : ι} {A B C : Finset κ} {D T S E : Finset ι}

private def side (A B W : Finset κ) := A ∪ (univ \ (B ∪ W))

private theorem split_score (f : Frame g p A B C) (he : #A = #B) (W : Finset κ) :
    score g (cutSign (side A B W)) p = 8 * (#A : ℤ) * #B := by
  let X := side A B W
  have ha {j : κ} (hj : j ∈ A) : j ∈ X := mem_union_left _ hj
  have hb {j : κ} (hj : j ∈ B) : j ∉ X := by
    simp [X, side, disjoint_right.mp f.ab hj, hj]
  have hab : rectangle (cutSign X) A B = (#A : ℤ) * #B * 4 := by
    apply rectangle_eq
    exact fun _ hj _ hk => by simp [cutSign, ha hj, hb hk]
  let w (j : κ) : ℤ := if j ∈ X then -4 else 4
  have hac : rectangle (cutSign X) A C = (#A : ℤ) * ∑ j ∈ C, w j := by
    unfold rectangle
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hj => sum_congr rfl fun _ _ => by simp [cutSign, w, ha hj]
  have hbc : rectangle (cutSign X) B C = -(#B : ℤ) * ∑ j ∈ C, w j := by
    unfold rectangle
    rw [neg_mul, ← nsmul_eq_mul, ← sum_const, ← sum_neg_distrib]
    refine sum_congr rfl fun _ hj => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ X <;> simp [cutSign, w, hb hj, hk]
  rw [f.score_eq (cutSign_comm X), hab, hac, hbc, he]
  ring

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

private theorem selected_cross (hx : oddRows g p = A ∪ B) (hi : i ∈ selected g p D S) :
    score g (cutSign (side A B (D.biUnion (active g)))) i = 16 := by
  let W := D.biUnion (active g)
  let X := side A B W
  obtain ⟨hi, hc, hl⟩ := mem_filter.mp hi
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  obtain ⟨hl', hc', _⟩ := f.leaves hn
  have ha : a ∉ W := h.free_center hi (by rw [centers, hc']; simp)
  have ho : a ∉ A ∪ B := by
    intro he
    have hh : a ∈ centers g i ∩ oddRows g p := by simp [centers, hc', hx, he]
    rw [hc] at hh
    exact notMem_empty _ hh
  have hu : a ∈ X := by
    simp only [mem_union, not_or] at ho
    simp [X, side, ho.2, ha]
  have hv (j) (hj : j ∈ oddRows g i) : j ∉ X := by
    obtain ⟨hw, he⟩ := mem_sdiff.mp (hl hj)
    rw [hx, mem_union, not_or] at he
    simp [X, side, he.1, W, hw]
  rw [f.star_score hn (cutSign_comm X)]
  simp [cutSign, hu, hv b (by simp [hl']), hv c (by simp [hl'])]

private theorem split_cut (f : Frame g p A B C) (hx : oddRows g p = A ∪ B)
    (he : #A = #B) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    84 * (#A * #B) + 840 * #D ≤ 84 * (Fintype.card ι + 10 * #A + 5 * #S) +
      J ^ 2 + 552 * ∑ i ∈ E, siteLoad g i := by
  let W := D.biUnion (active g)
  let V := selected g p D S
  have hv : V ⊆ S := filter_subset _ _
  have hc : #(W ∩ side A B W) ≤ #A := by
    apply card_le_card
    intro j hj
    obtain ⟨hw, he⟩ := mem_inter.mp hj
    exact (mem_union.mp he).resolve_right fun hh => (mem_sdiff.mp hh).2 (mem_union_right _ hw)
  have hu := h.unit_cut_on _ (h.selected_simple f hx) hv (fun _ hi => h.selected_cross hx hi)
  rw [split_score f he] at hu
  have hd := h.unselected_bound
  rw [hx, card_union_of_disjoint f.ab, ← he] at hd
  have hs := card_sdiff_add_card_eq_card hv
  dsimp only
  apply Int.ofNat_le.mp
  push_cast
  have ht : 2 * (#D : ℤ) ≤ 2 * #A + #S + #V + ∑ i ∈ E, (siteLoad g i : ℤ) := by
    have ht' : 2 * #D ≤ 2 * #A + #S + #V + ∑ i ∈ E, siteLoad g i := by
      unfold V at hs ⊢
      omega
    exact_mod_cast ht'
  unfold W at hc
  unfold V at ht
  linarith only [hu, ht, Int.ofNat_le.mpr hc]

private theorem outside_cut (f : Frame g p A B C) (hx : oddRows g p = A ∪ B) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    84 * (#C * #A + #C * #B) + 168 * #D ≤
      84 * (#A * #B + Fintype.card ι + 5 * #S) + J ^ 2 + 384 * ∑ i ∈ E, siteLoad g i := by
  have hc : #(D.biUnion (active g) ∩ C) ≤ #(D.biUnion (active g) \ oddRows g p) := by
    apply card_le_card
    rw [hx]
    intro j hj
    obtain ⟨hw, he⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hw, disjoint_right.mp (disjoint_union_left.mpr ⟨f.ac, f.bc⟩) he⟩
  have := h.endpoint_cut f.rotate.rotate
  have := h.outside_bound
  omega

/-- Three alternatives for a peak with at least `3t+3` rows.
At `3t+4` and above with no class larger than `t+2`, either
the non-odd class alone has size `t+2` or both odd classes
have that size. -/
theorem high_cuts {t z : ℕ} (hl : 3 * t + 3 ≤ siteLoad g p) (hn : 0 < #(oddRows g p))
    (hz : 1 ≤ z) (hu : z ≤ narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    let H := ∑ i ∈ E, siteLoad g i
    let n := Fintype.card ι
    (∃ a, t + 2 ≤ a ∧ (siteLoad g p = 3 * t + 3 ∨ t + 3 ≤ a) ∧ a + 2 * z ≤ siteLoad g p ∧
      126 * a * siteLoad g p + 168 * #D ≤ 21 * (5 * a ^ 2 + siteLoad g p ^ 2) +
        84 * (n + 2 * a + #S) + J ^ 2 + 216 * H) ∨
    (siteLoad g p = 3 * t + 4 ∧ 84 * (t ^ 2 + 4 * t + 3) + 168 * #D ≤
      84 * (n + 5 * #S) + J ^ 2 + 384 * H) ∨
    (84 * (t + 2) ^ 2 + 840 * #D ≤ 84 * (n + 10 * (t + 2) + 5 * #S) + J ^ 2 + 552 * H) := by
  intro J H n
  rcases oddRows_eq g p with he | ⟨u, he⟩
  · rw [he.2.2, card_empty] at hn
    omega
  obtain ⟨A, B, C, f, hu'⟩ := Frame.of_label g p u
  have hx := he.trans hu'
  have := f.min_le
  have := f.rotate.min_le
  obtain ⟨hb, ha⟩ := f.imbalance hx (by omega) (by omega)
  have := f.load
  by_cases hm : siteLoad g p = 3 * t + 3 ∨ t + 3 ≤ max #A (max #B #C)
  · obtain ⟨a, ha', hc, hp⟩ := h.cut_at_max f hu
    exact Or.inl ⟨a, by omega, by omega, hc, hp⟩
  by_cases hc : #C = t + 2
  · have he : #A = t + 1 := by omega
    have hh : #B = t + 1 := by omega
    have hp := h.outside_cut f hx
    rw [he, hh, hc] at hp
    right; left
    refine ⟨by omega, ?_⟩
    unfold J H n
    linarith only [hp]
  have he : #A = t + 2 := by omega
  have hh : #B = t + 2 := by omega
  have hp := h.split_cut f hx (he.trans hh.symm)
  rw [he, hh, ← pow_two] at hp
  exact Or.inr (Or.inr hp)

end SitePartition

end Symp.Checks.Corners
