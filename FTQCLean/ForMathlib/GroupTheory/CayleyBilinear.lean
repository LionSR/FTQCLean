/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.CayleyFamily

/-!
# Weighted mixing for a labelled graph

Bound the bilinear form of a directed regular graph by its constant mode
and the arithmetic mean of the two squared norms times a singular value
bound. Only the input to the adjacency operator needs centering.
-/

open Finset

namespace CayleyFamily

variable {G ι : Type*} [Fintype G] [Nonempty G] [Fintype ι]

/-- **Weighted mixing** with the spectral bound on the squared norm.
The labels can include repetitions, loops and directed edges. -/
theorem bilinear_le (adj : G → ι → G) {lam : ℝ} (hlam : 0 < lam)
    (hs : ∀ w : G → ℝ, ∑ x, w x = 0 →
      ∑ x, (∑ i, w (adj x i)) ^ 2 ≤ lam ^ 2 * ∑ x, w x ^ 2)
    (f g : G → ℝ) :
    ∑ x, f x * (∑ i, g (adj x i)) ≤
      Fintype.card ι * (∑ x, f x) * (∑ x, g x) / Fintype.card G +
        lam / 2 * ((∑ x, f x ^ 2) + ∑ x, g x ^ 2) := by
  let m := (∑ x, g x) / Fintype.card G
  let w (x : G) := g x - m
  let T (x : G) := ∑ i, w (adj x i)
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h0 : ∑ x, w x = 0 := by
    simp only [w, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, m]
    rw [mul_div_cancel₀ _ hG.ne', sub_self]
  have hv : ∑ x, w x ^ 2 ≤ ∑ x, g x ^ 2 := by
    have he (x : G) : g x ^ 2 = w x ^ 2 + 2 * m * w x + m ^ 2 := by unfold w; ring
    simp_rw [he]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have ht : ∑ x, T x ^ 2 ≤ lam ^ 2 * ∑ x, g x ^ 2 :=
    (hs w h0).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  have hu : 2 * lam * (∑ x, f x * T x) ≤
      lam ^ 2 * (∑ x, f x ^ 2) + ∑ x, T x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (lam * f x - T x)]
  have he (x : G) : ∑ i, g (adj x i) = T x + Fintype.card ι * m := by
    simp [T, w, sum_sub_distrib]
  simp_rw [he, mul_add]
  rw [sum_add_distrib, ← sum_mul, add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold m
    ring
  · apply le_of_mul_le_mul_left _ hlam
    linarith

end CayleyFamily
