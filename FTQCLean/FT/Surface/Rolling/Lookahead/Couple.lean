/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Joint

/-!
# Product and subtraction rules on the physical ledger

These are unconditional event bounds. Subtract an upper bound
on a global bad event only once, without conditioning on the
support inside a window.
-/

open Finset SurfaceComputation SurfaceComputation.ToggleLaw

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {p : ℝ}

theorem product (p : ℝ) (E : Finset I → Prop) (F : Finset J → Prop) :
    chance p (fun T : Finset (I ⊕ J) => E T.toLeft ∧ F T.toRight) =
      chance p E * chance p F := by
  classical
  unfold chance
  rw [sum_filter, ← (Finset.sumEquiv (α := I) (β := J)).toEquiv.symm.sum_comp,
    Fintype.sum_prod_type, sum_filter, sum_filter, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun L _ => ?_
  change @ite ℝ (E (S.disjSum L).toLeft ∧ F (S.disjSum L).toRight) (Classical.propDecidable _)
    (weight p (S.disjSum L)) 0 = _
  by_cases a : E S <;> by_cases b : F L <;> simp [Joint.factor, a, b]

theorem subtract (hp : 0 ≤ p) (hu : p ≤ 1) (E F G : Finset I → Prop)
    (h : ∀ s, E s → ¬ F s → G s) :
    chance p E - chance p F ≤ chance p G := by
  classical
  unfold chance
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  have a : 0 ≤ weight p S := faultWeight_nonneg (fun _ => hp) (fun _ => hu) S
  by_cases e : E S
  · by_cases f : F S
    · rw [ite_eq_left e, ite_eq_left f, sub_self]
      split <;> first | exact a | exact le_rfl
    rw [ite_eq_left e, ite_eq_right f, ite_eq_left (h S e f), sub_zero]
  rw [ite_eq_right e]
  split_ifs <;> linarith only [a]

theorem dominated (hp : 0 ≤ p) (hu : p ≤ 1) (d : Finset I → F2 → ℝ)
    (prob : ∀ T, IsProbDist (d T)) (E : Finset I → Prop)
    (h : ∀ T, ¬ E T → d T 1 = 0) : mix p d 1 ≤ chance p E := by
  classical
  rw [chance, sum_filter]
  refine sum_le_sum fun S _ => ?_
  split
  · exact mul_le_of_le_one_right (faultWeight_nonneg (fun _ => hp) (fun _ => hu) _)
      ((single_le_sum (fun i _ => (prob S).nonneg i) (mem_univ 1)).trans (prob S).sum_eq_one.le)
  next he => rw [h S he, mul_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds
