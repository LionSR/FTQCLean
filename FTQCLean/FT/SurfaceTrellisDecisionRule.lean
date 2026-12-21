/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# The equal-prior binary decision on a finite record

At a likelihood tie a fair coin gives a rule that respects
exchange of the two hypotheses. The excess of the two correct
probabilities over one is exactly the total variation distance.
-/

open Finset

namespace SurfaceComputation.Marked.Rule

noncomputable def accept (x y : ℝ) := if y < x then 1 else if x < y then 0 else (1 / 2 : ℝ)

theorem interval (x y : ℝ) : 0 ≤ accept x y ∧ accept x y ≤ 1 := by
  unfold accept
  split_ifs <;> norm_num

theorem flip (x y : ℝ) : accept y x = 1 - accept x y := by
  unfold accept
  split_ifs <;> linarith

theorem pointwise (x y u : ℝ) (h : 0 ≤ u) (t : u ≤ 1) :
    (x - y) * u ≤ (x - y) * accept x y := by
  rcases lt_trichotomy x y with a|a|a
  · rw [accept, ite_eq_right (not_lt.mpr a.le), ite_eq_left a, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.le) h
  · rw [a, sub_self, zero_mul, zero_mul]
  rw [accept, ite_eq_left a, mul_one]
  exact mul_le_of_le_one_right (sub_nonneg.mpr a.le) t

variable {A : Type} [Fintype A] {f g : A → ℝ} (hf : IsProbDist f) (hg : IsProbDist g)

include hf hg

theorem best :
    ∑ a, f a * accept (f a) (g a) - ∑ a, g a * accept (f a) (g a) = statDist f g := by
  have eq (x y : ℝ) : (x - y) * accept x y = (|x - y| + (x - y)) / 2 := by
    rcases lt_trichotomy x y with a|a|a
    · rw [accept, ite_eq_right (not_lt.mpr a.le), ite_eq_left a,
        abs_of_nonpos (sub_nonpos.mpr a.le)]
      ring
    · simp [a]
    rw [accept, ite_eq_left a, abs_of_nonneg (sub_nonneg.mpr a.le)]
    ring
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul, eq, ← sum_div, sum_add_distrib, sum_sub_distrib, hf.sum_eq_one, hg.sum_eq_one]
  unfold statDist
  ring

theorem bound (u : A → ℝ) (h : ∀ a, 0 ≤ u a ∧ u a ≤ 1) :
    ∑ a, f a * u a - ∑ a, g a * u a ≤ statDist f g := by
  rw [← best hf hg, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact sum_le_sum fun a _ => pointwise _ _ _ (h a).1 (h a).2

end SurfaceComputation.Marked.Rule
