/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.QuadraticPolySum
import FTQCLean.ForMathlib.FiniteField.SupersingularCount

/-!
# Moments of character sums over a two-parameter family (Birch)

Let `F` be a finite field of odd characteristic with `q` elements and quadratic character `χ`.
For `g : F → F` consider the family `f_{a,b}(x) = g(x) + a x + b` and its character sums
`S(a, b) = ∑ₓ χ(f_{a,b}(x))`. For `g(x) = x³` these are `-a_p` of the elliptic curves
`y² = x³ + a x + b`.

* `sum_mul_shift`: `∑_b χ(b + u) χ(b + v) = q - 1` if `u = v` and `-1` otherwise;
* `sum_S`: `∑_{a,b} S(a, b) = 0`;
* `sum_S_sq` (**Birch**): `∑_{a,b} S(a, b)² = q² (q - 1)`: for `x ≠ y` the map
  `(a, b) ↦ (f_{a,b}(x), f_{a,b}(y))` is affine-bijective, so the cross terms cancel;
* `sum_card_curve_sub_sq`: for the curves `E_{a,b} : y² = x³ + a x + b`,
  `∑_{a,b} (#E_{a,b}(F) - q)² = q² (q - 1)` (affine points), and `∑_{a,b} (#E_{a,b}(F) - q) = 0`.

## References
* B. J. Birch, *How the number of points of an elliptic curve over a fixed prime field varies*,
  J. London Math. Soc. 43 (1968), 57–60.
-/

open Finset

namespace BirchMoments

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `∑_b χ(b + u) χ(b + v) = q [u = v] - 1`. -/
theorem sum_mul_shift (hF : ringChar F ≠ 2) (u v : F) :
    ∑ b : F, quadraticChar F (b + u) * quadraticChar F (b + v) =
      if u = v then (Fintype.card F : ℤ) - 1 else -1 := by
  have h := QuadraticPolySum.sum_quadratic hF one_ne_zero (u + v) (u * v)
  rw [map_one, mul_one] at h
  have e : ∀ b : F, quadraticChar F (b + u) * quadraticChar F (b + v) =
      quadraticChar F (1 * b ^ 2 + (u + v) * b + u * v) := fun b => by
    rw [← map_mul]; ring_nf
  rw [sum_congr rfl fun b _ => e b, h]
  have hd : (u + v) ^ 2 - 4 * (u * v) = (u - v) ^ 2 := by ring
  rw [hd, mul_one]
  simp only [pow_eq_zero_iff two_ne_zero, sub_eq_zero]

variable (g : F → F)

/-- The character sum `S(a, b) = ∑ₓ χ(g(x) + a x + b)`. -/
def S (a b : F) : ℤ := ∑ x, quadraticChar F (g x + a * x + b)

theorem sum_S (hF : ringChar F ≠ 2) : ∑ a : F, ∑ b : F, S g a b = 0 := by
  simp only [S]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [← quadraticChar_sum_zero hF]
  exact Fintype.sum_equiv (Equiv.addLeft (g x + a * x)) _ _ (fun _ => rfl)

/-- The cross terms vanish. -/
theorem cross_term (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ a : F, ∑ b : F, quadraticChar F (g x + a * x + b) * quadraticChar F (g y + a * y + b) =
      0 := by
  have e : ∀ a : F, ∑ b : F, quadraticChar F (g x + a * x + b) *
      quadraticChar F (g y + a * y + b) =
      (Fintype.card F : ℤ) * (if a = (g y - g x) / (x - y) then 1 else 0) - 1 := by
    intro a
    rw [sum_congr rfl fun b _ => by rw [add_comm (g x + a * x), add_comm (g y + a * y)],
      sum_mul_shift hF]
    have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hiff : g x + a * x = g y + a * y ↔ a = (g y - g x) / (x - y) := by
      rw [eq_div_iff hxy']
      constructor <;> intro h <;> linear_combination h
    by_cases h : a = (g y - g x) / (x - y)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]; ring
  rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, ← mul_sum, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Birch's second moment**: `∑_{a,b} S(a, b)² = q² (q - 1)`. -/
theorem sum_S_sq (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, S g a b ^ 2 = (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) := by
  have e : ∀ a b : F, S g a b ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (g x + a * x + b) * quadraticChar F (g y + a * y + b) := by
    intro a b
    rw [sq, S, sum_mul_sum]
  simp only [e]
  rw [sum_congr rfl fun a _ => sum_comm]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm]
  rw [sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm]
  have hdiag : ∀ x : F, ∑ y : F, ∑ a : F, ∑ b : F,
      quadraticChar F (g x + a * x + b) * quadraticChar F (g y + a * y + b) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
    intro x
    rw [sum_eq_single x (fun y _ hyx => cross_term g hF (Ne.symm hyx)) (by simp)]
    rw [sum_congr rfl fun a _ => by
      rw [sum_congr rfl fun b _ => by rw [add_comm (g x + a * x)], sum_mul_shift hF]]
    simp only [↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_congr rfl fun x _ => hdiag x, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Birch's moments for the affine curves `y² = x³ + a x + b`. -/
theorem sum_card_curve_sub_sq (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, ((#(SupersingularCount.curve fun x => x ^ 3 + a * x + b) : ℤ) -
      Fintype.card F) ^ 2 = (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) := by
  rw [← sum_S_sq (fun x => x ^ 3) hF]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [SupersingularCount.card_curve hF, S]
  ring

theorem sum_card_curve_sub (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, ((#(SupersingularCount.curve fun x => x ^ 3 + a * x + b) : ℤ) -
      Fintype.card F) = 0 := by
  rw [← sum_S (fun x => x ^ 3) hF]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [SupersingularCount.card_curve hF, S]
  ring

end BirchMoments
