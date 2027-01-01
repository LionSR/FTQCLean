/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Uniform

/-!
# Independent preparations with possibly different sizes

Each call starts a fresh zero preparation and ends in a noisy
destructive measurement. The exposed word includes every bit.
The chance of the all-zero ideal output is a product even when
the code distances and lookaheads vary across calls.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {k : ℕ} (m b : Fin k → ℕ) (p : ℝ)

noncomputable def trials (y : Fin k → F2) := ∏ i, law (m i) (b i) p (y i)

noncomputable def ideal (y : Fin k → F2) := ∏ i, Read.ideal (m i) (y i)

theorem ideal_word (y : Fin k → F2) : ideal m y = if y = 0 then 1 else 0 := by
  unfold ideal
  by_cases a : y = 0
  · simp [a, Read.ideal_eq]
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext a)
  have ne : 0 ≠ y i := Ne.symm hi
  rw [ite_eq_right a]
  exact prod_eq_zero (mem_univ i) ((Read.ideal_eq _ _).trans (ite_eq_right ne))

variable {p}

theorem normalized (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbDist (trials m b p) := by
  constructor
  · exact fun y => prod_nonneg fun i _ => (law_prob hp hu (m i) (b i)).nonneg (y i)
  unfold trials
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (law_prob hp hu _ _).sum_eq_one

theorem whole_word (hp : 0 ≤ p) (hu : p ≤ 1) :
    statDist (trials m b p) (ideal m) = 1 - ∏ i, law (m i) (b i) p 0 := by
  let d := trials m b p
  have prob := normalized m b hp hu
  have t : d 0 ≤ 1 := (single_le_sum (fun i _ => prob.nonneg i)
    (mem_univ 0)).trans prob.sum_eq_one.le
  have eq (y : Fin k → F2) : |d y - ideal m y| =
      d y + if y = 0 then 1 - 2 * d 0 else 0 := by
    rw [ideal_word]
    by_cases e : y = 0
    · subst y
      rw [ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr t), ite_eq_left rfl]
      ring
    rw [ite_eq_right e, sub_zero, abs_of_nonneg (prob.nonneg _), ite_eq_right e, add_zero]
  change 1 / 2 * ∑ y, |d y - ideal m y| = 1 - d 0
  have h : ∑ y, d y = 1 := prob.sum_eq_one
  simp_rw [eq, sum_add_distrib, h]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
