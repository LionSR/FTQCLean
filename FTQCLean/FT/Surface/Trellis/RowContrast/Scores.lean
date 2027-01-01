/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Product

/-!
# An exact score for independent binary words

Use plus one when the observed error word is likelier than its
complement, minus one in the reverse case and zero at a tie.
Its expectation is precisely their variation distance.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {J : Type} [Fintype J] [DecidableEq J] (p : ℝ)

noncomputable def vote (R : Finset J) : ℝ :=
  if weight p Rᶜ < weight p R then 1 else if weight p R < weight p Rᶜ then -1 else 0

theorem bounded (R : Finset J) : |vote p R| ≤ 1 := by
  unfold vote
  split_ifs <;> norm_num

theorem reversed (R : Finset J) : vote p Rᶜ = -vote p R := by
  simp only [vote, compl_compl]
  split_ifs <;> linarith

theorem aligned (R : Finset J) :
    (weight p R - weight p Rᶜ) * vote p R = |weight p R - weight p Rᶜ| := by
  rcases lt_trichotomy (weight p R) (weight p Rᶜ) with h|h|h
  · rw [vote, ite_eq_right h.not_gt, ite_eq_left h, abs_of_neg (sub_neg.mpr h)]
    ring
  · rw [h, sub_self, zero_mul, abs_zero]
  rw [vote, ite_eq_left h, mul_one, abs_of_pos (sub_pos.mpr h)]

theorem mean_vote (J : Type) [Fintype J] [DecidableEq J] :
    ∑ R : Finset J, weight p R * vote p R = contrast p J := by
  rw [contrast, eq_div_iff (by norm_num), mul_two]
  conv_lhs => rhs; rw [← (complement J).sum_comp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  change _ + weight p Rᶜ * vote p Rᶜ = _
  rw [reversed, mul_neg, ← sub_eq_add_neg, ← sub_mul, aligned]

end SurfaceComputation.ToggleLaw
