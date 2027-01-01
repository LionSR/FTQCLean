/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Scores

/-!
# Multiplying the independent row contrasts

Refreshing the Bernoulli flags on a row leaves the product of
all other row scores unchanged. Marginalization on disjoint
regions therefore multiplies the individual expectations.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : ℝ) (g : U → J ↪ I)

omit [Fintype I] [DecidableEq J] in
theorem untouched (i j : U) (h : Disjoint (region (g i)) (region (g j)))
    (S : Finset I) (R : Finset J) :
    restrict (g j) (replace (g i) S R) = restrict (g j) S := by
  ext a
  have ne : g j a ∉ region (g i) := fun e => disjoint_left.mp h e (entry (g j) a)
  simp only [restrict, mem_filter, off _ _ _ ne]

noncomputable def ballot (L : Finset U) (S : Finset I) :=
  ∏ j ∈ L, vote p (restrict (g j) S)

theorem factor_vote (L : Finset U)
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (region (g i)) (region (g j))) :
    ∑ S, weight p S * ballot p g L S = contrast p J ^ L.card := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [ballot, weight, sum_faultWeight]
  | @insert i L hi ih =>
    have inside (j) (h : j ∈ L) : j ∈ insert i L := mem_insert_of_mem h
    have e (S : Finset I) :
        refresh (g i) p (ballot p g (insert i L)) S = contrast p J * ballot p g L S := by
      rw [refresh, ← mean_vote, sum_mul]
      refine sum_congr rfl fun R _ => ?_
      rw [ballot, prod_insert hi, read_back, mul_assoc, ballot]
      congr 2
      exact prod_congr rfl fun j hj => congrArg (vote p)
        (untouched g i j (sep _ (mem_insert_self _ _) j (inside _ hj)
          (fun a => hi (a.symm ▸ hj))) S R)
    rw [card_insert_of_notMem hi, pow_succ', ← stationary (g i)]
    simp_rw [e, mul_left_comm (weight p _) (contrast p J), ← mul_sum]
    exact congrArg (contrast p J * ·) (ih fun x hx y hy => sep _ (inside x hx) _ (inside y hy))

end SurfaceComputation.ToggleLaw
