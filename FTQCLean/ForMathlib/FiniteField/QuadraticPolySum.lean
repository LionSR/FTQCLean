/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ConicCount

/-!
# Character sums of quadratic polynomials

Let `F` be a finite field of odd characteristic with `q` elements and quadratic character `χ`.

* `sum_comp_sq`: `∑ᵤ g(u²) = ∑ₜ (1 + χ(t)) g(t)`;
* `sum_sq_sub`: `∑ᵤ χ(u² - D) = -1` for `D ≠ 0`;
* `sum_quadratic` (**Jacobsthal–Lehmer**): for `a ≠ 0`,
  `∑ₓ χ(a x² + b x + c) = -χ(a)` if `b² - 4ac ≠ 0`, and `(q - 1) χ(a)` if `b² - 4ac = 0`.
-/

open Finset

namespace QuadraticPolySum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_comp_sq (hF : ringChar F ≠ 2) (g : F → ℤ) :
    ∑ u : F, g (u ^ 2) = ∑ t : F, (quadraticChar F t + 1) * g t := by
  rw [← sum_fiberwise_of_maps_to (g := fun u : F => u ^ 2) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2], sum_const, nsmul_eq_mul,
    ← quadraticChar_card_sqrts hF t, Set.toFinset_ofPred]

theorem sum_sq_sub (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) :
    ∑ u : F, quadraticChar F (u ^ 2 - D) = -1 := by
  rw [sum_comp_sq hF (fun t => quadraticChar F (t - D))]
  simp only [add_mul, one_mul, sum_add_distrib]
  have h1 : ∑ t : F, quadraticChar F (t - D) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_equiv (Equiv.subRight D) _ _ (fun _ => rfl)
  have h2 : ∑ t : F, quadraticChar F t * quadraticChar F (t - D) = -1 := by
    have := ConicCount.sum_mul_sub hF hD
    have hm : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
      rw [← map_mul]; norm_num
    calc ∑ t : F, quadraticChar F t * quadraticChar F (t - D)
        = quadraticChar F (-1) * ∑ t : F, quadraticChar F t * quadraticChar F (D - t) := by
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [show t - D = -1 * (D - t) by ring, map_mul]
          ring
      _ = -1 := by rw [this]; linear_combination -hm
  rw [h1, h2, add_zero]

/-- **Quadratic character sums of quadratic polynomials.** -/
theorem sum_quadratic (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      if b ^ 2 - 4 * a * c = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a
      else -quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  set D := b ^ 2 - 4 * a * c
  have hχa : quadraticChar F a * quadraticChar F a = 1 := by
    rw [← sq, quadraticChar_sq_one ha]
  have hχ4 : quadraticChar F (4 * a) = quadraticChar F a := by
    rw [map_mul, show (4 : F) = 2 ^ 2 by norm_num, map_pow, quadraticChar_sq_one h2, one_mul]
  -- `4a (a x² + b x + c) = (2 a x + b)² - D`
  have key : ∀ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      quadraticChar F a * quadraticChar F ((2 * a * x + b) ^ 2 - D) := by
    intro x
    rw [show (2 * a * x + b) ^ 2 - D = 4 * a * (a * x ^ 2 + b * x + c) by ring, map_mul, hχ4,
      ← mul_assoc, hχa, one_mul]
  rw [sum_congr rfl fun x _ => key x, ← mul_sum]
  have hsub : ∑ x : F, quadraticChar F ((2 * a * x + b) ^ 2 - D) =
      ∑ u : F, quadraticChar F (u ^ 2 - D) :=
    Fintype.sum_equiv ((Equiv.mulLeft₀ (2 * a) h2a).trans (Equiv.addRight b)) _ _
      (fun _ => rfl)
  rw [hsub]
  split_ifs with hD
  · rw [hD]
    simp only [sub_zero, map_pow]
    rw [← ConicCount.sum_sq_quadraticChar (F := F)]
    ring
  · rw [sum_sq_sub hF hD]
    ring

end QuadraticPolySum
