/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Colors

/-!
# Pricing the imbalance in class sizes

In the difference test an entire star costs nothing when it
misses the odd set of the peak. The parity budget controls how
many other stars there can be. For the cut test we retain the
full charge for each star.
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

private theorem star_difference (hi : i ∈ S) (A B : Finset κ) :
    let W := D.biUnion (active g)
    score g (difference.cost (color A B W)) i + 8 * (#(oddRows g i \ (A ∪ B)) : ℤ) ≤
      16 + 8 * (#(centers g i ∩ (A ∪ B)) : ℤ) := by
  intro W
  obtain ⟨a, b, c, hn, f⟩ := h.star i hi
  obtain ⟨hl, hc, _⟩ := f.leaves hn
  have ha : a ∉ W := h.free_center hi (by rw [centers, hc]; simp)
  rw [f.star_score hn (difference.cost_comm _), hl, centers, hc]
  have hh := card_sdiff_add_card_inter ({b, c} : Finset κ) (A ∪ B)
  rw [card_pair hn] at hh
  have hb := difference.cost_le (color A B W) a b
  have hd := difference.cost_le (color A B W) a c
  by_cases he : 0 < #(({a} : Finset κ) ∩ (A ∪ B))
  · omega
  by_cases he' : 0 < #(({b, c} : Finset κ) ∩ (A ∪ B))
  · omega
  have ha' : a ∉ A ∪ B := fun e => he (card_pos.mpr ⟨a, mem_inter.mpr ⟨by simp, e⟩⟩)
  have hb' : b ∉ A ∪ B := fun e => he' (card_pos.mpr ⟨b, mem_inter.mpr ⟨by simp, e⟩⟩)
  have hc' : c ∉ A ∪ B := fun e => he' (card_pos.mpr ⟨c, mem_inter.mpr ⟨by simp, e⟩⟩)
  have hz (j : κ) (hj : j ∉ A ∪ B) : difference.cost (color A B W) a j = 0 := by
    simp only [mem_union, not_or] at ha'
    have h3 : color A B W a = 3 := by simp [color, ha'.1, ha'.2, ha]
    unfold cost WeightTest.weight
    rcases color_other W hj with h | h <;> rw [h3, h] <;> decide
  rw [hz b hb', hz c hc']
  omega

theorem stars_difference (hx : oddRows g p = A ∪ B) :
    let W := D.biUnion (active g)
    (∑ i ∈ S, score g (difference.cost (color A B W)) i) + 16 * (#D : ℤ) ≤
      16 * (#S : ℤ) + 8 * (#(A ∪ B) : ℤ) + 8 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hh := sum_le_sum (s := S) fun i hi => h.star_difference hi A B
  have ht := h.star_budget
  rw [hx] at ht
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hh
  have hc := Int.ofNat_le.mpr ht
  push_cast at hc
  dsimp only
  omega

/-- Difference of two rectangles, in the orientation `B > C`. -/
theorem price_difference (f : Frame g p A B C) (hx : oddRows g p = A ∪ B) :
    6 * (#A : ℤ) * ((#B : ℤ) - #C) + 60 * (#D : ℤ) ≤
      30 * (#A : ℤ) + 36 * (#B : ℤ) + 48 * (#S : ℤ) +
      4 * (∑ i ∈ univ.erase p, (excess g i : ℤ)) ^ 2 +
      48 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  let W := D.biUnion (active g)
  have hh := h.test difference (color A B W)
  have hs := h.stars_difference hx
  have hd := difference_potential A B W
  rw [f.difference_score] at hh
  rw [card_union_of_disjoint f.ab, Nat.cast_add] at hs
  rw [show #W = _ from h.endpoint_count, Nat.cast_mul, Nat.cast_ofNat] at hd
  linarith only [hh, hs, hd]

/-- Compare the two sides of a cut, for `C > A` and `C > B`. -/
theorem price_cut (f : Frame g p A B C) :
    6 * ((#A : ℤ) * ((#C : ℤ) - #B) + (#B : ℤ) * ((#C : ℤ) - #A)) +
      12 * (#D : ℤ) ≤
      18 * ((Fintype.card κ : ℤ) - #A - #B) + 24 * (#S : ℤ) +
      4 * (∑ i ∈ univ.erase p, (excess g i : ℤ)) ^ 2 +
      24 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  let W := D.biUnion (active g)
  have hh := h.test cut (color A B W)
  have hs := h.stars_le cut (color A B W)
  have hd := cut_potential f.ab W
  rw [f.cut_score] at hh
  rw [show #W = _ from h.endpoint_count, Nat.cast_mul, Nat.cast_ofNat] at hd
  linarith only [hh, hs, hd]

end SitePartition

end Symp.Checks.Corners
