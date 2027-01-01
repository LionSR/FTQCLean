/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Contrast

/-!
# Tensorization for disjoint vulnerable sets

The test changes sign when any one block is complemented.
Averaging out a block preserves all remaining symmetries.
This gives an exponential bound in the number of blocks,
with the exact single-block contrast as the base.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : ℝ)

theorem range_contrast (J : Type) [Fintype J] [DecidableEq J] (hp : 0 < p) (hu : p < 1) :
    0 ≤ contrast p J ∧ contrast p J < 1 := by
  have pos (R : Finset J) : 0 < weight p R := by
    rw [weight, expand]
    apply prod_pos
    intro j _
    unfold factor
    have := sub_pos.mpr hu
    split <;> assumption
  have total : ∑ R : Finset J, weight p Rᶜ = 1 :=
    ((complement J).sum_comp (weight p)).trans (sum_faultWeight _)
  constructor
  · unfold contrast
    positivity
  unfold contrast
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ < ∑ R : Finset J, (weight p R + weight p Rᶜ) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro R _
      rw [abs_lt]
      constructor <;> linarith only [pos R, pos Rᶜ]
    _ = _ := by
      rw [sum_add_distrib, total, show ∑ R : Finset J, weight p R = 1 from sum_faultWeight _]
      norm_num

theorem product_limit (hp : 0 ≤ p) (hu : p ≤ 1) (b : ℝ)
    (g : U → (J ↪ I)) (L : Finset U)
    (separate : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (region (g i)) (region (g j)))
    (f : Finset I → ℝ) (bound : ∀ S, |f S| ≤ b)
    (anti : ∀ i ∈ L, OddOn (region (g i)) f) :
    |∑ S, weight p S * f S| ≤ (contrast p J) ^ L.card * b := by
  classical
  induction L using Finset.induction_on generalizing f b with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ S : Finset I, weight p S * b := by
        refine sum_le_sum fun S _ => ?_
        have h : 0 ≤ weight p S := faultWeight_nonneg (fun _ => hp) (fun _ => hu) S
        rw [abs_mul, abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (bound S) h
      _ = b := by rw [← sum_mul, show ∑ S : Finset I, weight p S = 1 from sum_faultWeight _,
        one_mul]
  | @insert i L hi ih =>
    have a := anti i (mem_insert_self i L)
    have h (j) (hj : j ∈ L) : j ∈ insert i L := by simp [hj]
    rw [card_insert_of_notMem hi, pow_succ, mul_assoc, ← stationary (g i)]
    refine ih _ (fun x hx y hy => separate _ (h _ hx) _ (h _ hy)) _
      (fun S => contracted _ _ _ S a bound) ?_
    intro j hj
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    exact preserved _ _ _ (separate i (mem_insert_self i L) j (h _ hj) ne) (anti j (h _ hj))

end SurfaceComputation.ToggleLaw
