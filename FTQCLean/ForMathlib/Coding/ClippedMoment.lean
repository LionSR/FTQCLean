/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ExtremalWeights

/-!
# A truncated linear Hamming cost from Chebyshev separation

Inside the exceptional ball, bound the Chebyshev filter by the chord
from its value at zero to one at the first regular weight. This retains
the contribution from every shell inside that ball.
-/

namespace Polynomial.HammingFilter

open Chebyshev

variable {N b : ℕ}

/-- The secant slope from one is increasing to the right of one. -/
private theorem T_secant {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 1 ≤ x)
    (he : t * (x - 1) = s * (y - 1)) (m : ℕ) :
    t * ((T ℝ m).eval x - 1) ≤ s * ((T ℝ m).eval y - 1) := by
  let E (k : ℕ) := s * ((T ℝ k).eval y - 1) - t * ((T ℝ k).eval x - 1)
  suffices ∀ k : ℕ, 0 ≤ E k ∧ E k ≤ E (k + 1) from sub_nonneg.mp (this m).1
  intro k
  induction k with
  | zero =>
    simp only [E, Nat.cast_zero, T_zero, eval_one, sub_self, mul_zero, le_refl, Nat.zero_add,
      Nat.cast_one, T_one, eval_X, he, and_self]
  | succ k ih =>
    have hxy : (T ℝ ((k : ℤ) + 1)).eval x ≤ (T ℝ ((k : ℤ) + 1)).eval y := by
      have hh := ih.1.trans ih.2
      simp only [E, Nat.cast_succ] at hh
      apply (mul_le_mul_iff_right₀ hs).mp
      linarith [mul_le_mul_of_nonneg_right hst
        (sub_nonneg.mpr (one_le_eval_T_real ((k : ℤ) + 1) hx))]
    have hh := mul_le_mul_of_nonneg_left hxy
      (mul_nonneg (hs.le.trans hst) (sub_nonneg.mpr hx))
    nth_rw 2 [he] at hh
    refine ⟨ih.1.trans ih.2, ?_⟩
    have hi := ih.2
    simp only [E, Nat.cast_succ, show (k : ℤ) + 1 + 1 = k + 2 by ring,
      T_add_two, eval_sub, eval_mul, eval_ofNat, eval_X] at hi ⊢
    linarith

/-- The rescaled filter deficit dominates the Hamming weight
truncated at `b+1`. -/
theorem gain_sub_eval_ge_min (hb : b + 1 < N) (m j : ℕ) (hj : j ≤ N) :
    (gain N b 0 m - 1) * (min j (b + 1) : ℕ) ≤
      ((b : ℝ) + 1) * (gain N b 0 m - (chebyshevPoly N b m).eval (j : ℝ)) := by
  have hN : (b : ℝ) + 1 < N := by exact_mod_cast hb
  by_cases h : b < j
  · have hf : (chebyshevPoly N b m).eval (j : ℝ) ≤ 1 :=
      (chebyshev (Nat.zero_le b) hb m).far _ h hj
    rw [min_eq_right h, Nat.cast_add, Nat.cast_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hf _) (by positivity)
  have hj' : (j : ℝ) ≤ b := by exact_mod_cast (not_lt.mp h)
  let D := (N : ℝ) - b - 1
  let x := ((N : ℝ) + b + 1 - 2 * j) / D
  let y := ((N : ℝ) + b + 1) / D
  have hD : 0 < D := by unfold D; linarith
  have hx : 1 ≤ x := by
    rw [show x = _ / D from rfl, le_div_iff₀ hD]
    unfold D
    linarith
  have he : ((b : ℝ) + 1) * (x - 1) = (b + 1 - j : ℝ) * (y - 1) := by
    unfold x y
    field_simp
    unfold D
    ring
  have ht := T_secant (by linarith : (0 : ℝ) < b + 1 - j) (by
    linarith [Nat.cast_nonneg (α := ℝ) j]) hx he m
  rw [min_eq_left (by omega), ← eval_chebyshevPoly_at (Nat.zero_le b) hb,
    eval_chebyshevPoly, eval_chebyshevPoly, Nat.cast_zero, mul_zero, sub_zero]
  unfold x y D at ht
  linarith

end Polynomial.HammingFilter
