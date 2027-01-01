/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Weights

/-!
# Comparing the three rectangles at a peak

Use separate colors for the two odd classes `A` and `B`.
Off that cut, distinguish endpoints of single edges (`W`)
from the remaining vertices. This distinction gives positive
weight to a star with both leaves among the endpoints and its
center free, all outside the odd set.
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

theorem matching_potential (A B W : Finset κ) :
    (∑ j ∈ W, matching.potential (color A B W j)) ≤ 3 * (#(A ∪ B) : ℤ) - 2 * #W := by
  have hm : (∑ j ∈ W, matching.potential (color A B W j)) =
      ∑ j ∈ W, ((if j ∈ A ∪ B then (3 : ℤ) else 0) - 2) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      simp [color, matching, ha, hb, hj]
  rw [hm, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter]
  simp only [sum_const, nsmul_eq_mul]
  have ha : #(W ∩ (A ∪ B)) ≤ #(A ∪ B) := card_le_card inter_subset_right
  omega

theorem cut_potential (A B W : Finset κ) :
    (∑ j ∈ W, cut.potential (color A B W j)) = 6 * (#(W \ (A ∪ B)) : ℤ) - 2 * #W := by
  have hm : (∑ j ∈ W, cut.potential (color A B W j)) =
      ∑ j ∈ W, ((if j ∉ A ∪ B then (6 : ℤ) else 0) - 2) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      simp [color, cut, ha, hb, hj]
  rw [hm, sum_sub_distrib, ← sum_filter,
    show (W.filter fun j => j ∉ A ∪ B) = W \ (A ∪ B) by ext; simp]
  simp [mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ι} {g : κ → Symp ι F2}

theorem Frame.color_last (f : Frame g p A B C) (W : Finset κ) (hj : j ∈ C) :
    color A B W j = 2 ∨ color A B W j = 3 :=
  color_other W (disjoint_right.mp (disjoint_union_left.mpr ⟨f.ac, f.bc⟩) hj)

theorem Frame.matching_score (f : Frame g p A B C) (W : Finset κ) :
    score g (matching.weight (color A B W)) p =
      2 * ((#A : ℤ) * ((#B : ℤ) - #C) + (#B : ℤ) * ((#A : ℤ) - #C)) := by
  let w := matching.weight (color A B W)
  have hab : rectangle w A B = (#A : ℤ) * #B * 2 := by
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
  have hbc : rectangle w B C = (#B : ℤ) * #C * -1 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_right W f.ab hj, h] <;> decide
  rw [f.score_eq (matching.symmetric _), hab, hac, hbc]
  ring

theorem Frame.cut_score (f : Frame g p A B C) (W : Finset κ) :
    score g (cut.weight (color A B W)) p =
      4 * ((#A : ℤ) * ((#C : ℤ) - #B) + (#B : ℤ) * ((#C : ℤ) - #A)) := by
  let w := cut.weight (color A B W)
  have hab : rectangle w A B = (#A : ℤ) * #B * -4 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rw [color_left B W hj, color_right W f.ab hk]
    decide
  have hac : rectangle w A C = (#A : ℤ) * #C * 2 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_left B W hj, h] <;> decide
  have hbc : rectangle w B C = (#B : ℤ) * #C * 2 := by
    apply rectangle_eq
    intro j hj k hk
    unfold w WeightTest.weight
    rcases f.color_last W hk with h | h <;> rw [color_right W f.ab hj, h] <;> decide
  rw [f.score_eq (cut.symmetric _), hab, hac, hbc]
  ring

end Symp.Checks.Corners
