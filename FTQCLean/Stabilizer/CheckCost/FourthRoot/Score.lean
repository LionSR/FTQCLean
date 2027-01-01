/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Classes

/-!
# Signed weights on local anticommutation graphs

Count ordered edges, so a symmetric weight on an undirected
edge contributes twice. A frame evaluates the sum by three
rectangles. For weights up to four, a general site costs at most
eight thirds the square of its load.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} {A B C : Finset κ} {w : κ → κ → ℤ}

/-- Sum over a rectangle of row pairs. -/
def rectangle (w : κ → κ → ℤ) (A B : Finset κ) := ∑ j ∈ A, ∑ k ∈ B, w j k

theorem rectangle_comm (hs : ∀ j k, w j k = w k j) (A B : Finset κ) :
    rectangle w A B = rectangle w B A := by
  unfold rectangle
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => hs j k

theorem rectangle_eq {m : ℤ} (h : ∀ j ∈ A, ∀ k ∈ B, w j k = m) :
    rectangle w A B = (#A : ℤ) * #B * m := by
  calc
    _ = ∑ _ ∈ A, ∑ _ ∈ B, m :=
      sum_congr rfl fun j hj => sum_congr rfl fun k hk => h j hj k hk
    _ = _ := by simp [mul_assoc]

variable [Fintype κ] {g : κ → Symp ι F2} {i : ι}

/-- Sum of the weights on ordered anticommuting pairs at `i`. -/
def score (g : κ → Symp ι F2) (w : κ → κ → ℤ) (i : ι) :=
  ∑ j, ∑ k ∈ opponents g i j, w j k

theorem score_sum (g : κ → Symp ι F2) (w : κ → κ → ℤ) (V : Finset ι) :
    (∑ i ∈ V, score g w i) =
      ∑ j, ∑ k, (#(V.filter fun i => cross g i j k ≠ 0) : ℤ) * w j k := by
  unfold score opponents
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem Frame.score_eq (f : Frame g i A B C) (hs : ∀ j k, w j k = w k j) :
    score g w i = 2 * (rectangle w A B + rectangle w A C + rectangle w B C) := by
  let r (j) := ∑ k ∈ opponents g i j, w j k
  have h : score g w i = ∑ j ∈ active g i, r j := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro j _ hj
    exact sum_eq_zero fun k hk => (hj (cross_active (mem_opponents.mp hk))).elim
  have block {X Y Z : Finset κ} (a : Frame g i X Y Z) :
      (∑ j ∈ X, r j) = rectangle w X Y + rectangle w X Z := by
    unfold r rectangle
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [a.oppA j hj, sum_union a.bc]
  rw [h, f.cover, sum_union (disjoint_union_left.mpr ⟨f.ac, f.bc⟩), sum_union f.ab,
    block f, block f.rotate, block f.rotate.rotate, rectangle_comm hs B A,
    rectangle_comm hs C A, rectangle_comm hs C B]
  omega

theorem Frame.edge_score {a b : κ} (f : Frame g i {a} {b} ∅)
    (hs : ∀ j k, w j k = w k j) : score g w i = 2 * w a b := by
  simp [f.score_eq hs, rectangle]

theorem Frame.tri_score {a b c : κ} (f : Frame g i {a} {b} {c})
    (hs : ∀ j k, w j k = w k j) :
    score g w i = 2 * (w a b + w a c + w b c) := by
  simp [f.score_eq hs, rectangle]

theorem Frame.star_score {a b c : κ} (f : Frame g i {a} {b, c} ∅) (hn : b ≠ c)
    (hs : ∀ j k, w j k = w k j) :
    score g w i = 2 * (w a b + w a c) := by
  simp [f.score_eq hs, rectangle, hn]

omit [DecidableEq κ] in
theorem score_bound_four (g : κ → Symp ι F2) (i : ι) (hs : ∀ j k, w j k = w k j)
    (hb : ∀ j k, w j k ≤ 4) : 3 * score g w i ≤ 8 * (siteLoad g i : ℤ) ^ 2 := by
  classical
  have hh (X Y : Finset κ) : rectangle w X Y ≤ (#X : ℤ) * #Y * 4 :=
    (sum_le_sum fun j _ => sum_le_sum fun k _ => hb j k).trans_eq (by simp [mul_assoc])
  have f := Frame.xyz g i
  rw [f.load, f.score_eq hs]
  push_cast
  let A := xr g i
  let B := zr g i
  let C := yr g i
  linarith only [hh A B, hh A C, hh B C, sq_nonneg ((#A : ℤ) - #B),
    sq_nonneg ((#A : ℤ) - #C), sq_nonneg ((#B : ℤ) - #C)]

end Symp.Checks.Corners
