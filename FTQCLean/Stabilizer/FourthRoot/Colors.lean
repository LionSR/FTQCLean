/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Weights

/-!
# Comparing the three rectangles at a peak

Use separate colors for the two odd classes `A` and `B`.
Off that cut, distinguish endpoints of single edges (`W`)
from the remaining vertices. This distinction allows the
first test to ignore most of the stars.
-/

open Finset

namespace Symp.Checks.Corners

open WeightTest

variable {κ : Type*} [DecidableEq κ] {A B C W : Finset κ} {j : κ}

def color (A B W : Finset κ) (j : κ) : Fin 4 :=
  if j ∈ A then 0 else if j ∈ B then 1 else if j ∈ W then 2 else 3

theorem color_left (B W : Finset κ) (hj : j ∈ A) : color A B W j = 0 := ite_eq_left hj

theorem color_right (W : Finset κ) (hd : Disjoint A B) (hj : j ∈ B) :
    color A B W j = 1 := by simp [color, hj, disjoint_right.mp hd hj]

theorem color_other (W : Finset κ) (hj : j ∉ A ∪ B) :
    color A B W j = 2 ∨ color A B W j = 3 := by
  simp only [mem_union, not_or] at hj
  by_cases h : j ∈ W <;> simp [color, hj.1, hj.2, h]

theorem difference_potential (A B W : Finset κ) :
    (∑ j ∈ W, difference.potential (color A B W j)) ≤ (#A : ℤ) + 2 * #B - #W := by
  have hm : (∑ j ∈ W, difference.potential (color A B W j)) ≤
      ∑ j ∈ W, ((if j ∈ A then (1 : ℤ) else 0) + (if j ∈ B then 2 else 0) - 1) := by
    refine sum_le_sum fun j hj => ?_
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      simp [color, difference, ha, hb, hj]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, filter_mem_eq_inter] at hm
  simp only [sum_const, nsmul_eq_mul, mul_one] at hm
  have ha : #(W ∩ A) ≤ #A := card_le_card inter_subset_right
  have hb : #(W ∩ B) ≤ #B := card_le_card inter_subset_right
  omega

theorem cut_potential [Fintype κ] (hd : Disjoint A B) (W : Finset κ) :
    (∑ j ∈ W, cut.potential (color A B W j)) ≤
      3 * ((Fintype.card κ : ℤ) - #A - #B) - #W := by
  have hm : (∑ j ∈ W, cut.potential (color A B W j)) =
      ∑ j ∈ W, ((if j ∉ A ∪ B then (3 : ℤ) else 0) - 1) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      simp [color, cut, ha, hb, hj]
  rw [hm, sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hh : Disjoint (W.filter fun j => j ∉ A ∪ B) (A ∪ B) :=
    disjoint_left.mpr fun _ hj => (mem_filter.mp hj).2
  have hc := card_le_univ ((W.filter fun j => j ∉ A ∪ B) ∪ (A ∪ B))
  rw [card_union_of_disjoint hh, card_union_of_disjoint hd] at hc
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ι} {g : κ → Symp ι F2}

theorem Frame.color_last (f : Frame g p A B C) (W : Finset κ) (hj : j ∈ C) :
    color A B W j = 2 ∨ color A B W j = 3 :=
  color_other W (disjoint_right.mp (disjoint_union_left.mpr ⟨f.ac, f.bc⟩) hj)

theorem Frame.difference_score (f : Frame g p A B C) (W : Finset κ) :
    score g (difference.weight (color A B W)) p = 2 * (#A : ℤ) * ((#B : ℤ) - #C) := by
  let w := difference.weight (color A B W)
  have hab : rectangle w A B = (#A : ℤ) * #B * 1 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rw [color_left B W hj, color_right W f.ab hk]
    decide
  have hac : rectangle w A C = (#A : ℤ) * #C * -1 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_left B W hj, h] <;> decide
  have hbc : rectangle w B C = (#B : ℤ) * #C * 0 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_right W f.ab hj, h] <;> decide
  rw [f.score_eq (difference.symmetric _), hab, hac, hbc]
  ring

theorem Frame.cut_score (f : Frame g p A B C) (W : Finset κ) :
    score g (cut.weight (color A B W)) p =
      2 * ((#A : ℤ) * ((#C : ℤ) - #B) + (#B : ℤ) * ((#C : ℤ) - #A)) := by
  let w := cut.weight (color A B W)
  have hab : rectangle w A B = (#A : ℤ) * #B * -2 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rw [color_left B W hj, color_right W f.ab hk]
    decide
  have hac : rectangle w A C = (#A : ℤ) * #C * 1 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_left B W hj, h] <;> decide
  have hbc : rectangle w B C = (#B : ℤ) * #C * 1 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_right W f.ab hj, h] <;> decide
  rw [f.score_eq (cut.symmetric _), hab, hac, hbc]
  ring

end Symp.Checks.Corners
