/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.PowerSeries.Binomial
import FTQCLean.ForMathlib.PowerSeries.ChangeOfVariables
import Mathlib.Tactic.LinearCombination

/-!
# The binomial series `(1 + X)^r` under `X ↦ X (2 + X)`

* `PowerSeries.binomialSeries_ode`: `(1 + X) · ((1 + X)^r)' = r (1 + X)^r`.
* `PowerSeries.eq_of_ode`: a power series `F` with `(1 + X) F' = c F` is determined by its constant
  coefficient (characteristic zero).
* `PowerSeries.binomialSeries_subst`: `(1 + X)^r` at `X (2 + X)` is `(1 + X)^(2r)`, for every `r`.
  Since `1 + X (2 + X) = (1 + X)²`, this is the formal `((1 + X)²)^r = (1 + X)^(2r)`.
-/

open PowerSeries

namespace PowerSeries

variable {R : Type*} [Field R] [CharZero R]

theorem coeff_one_add_X_mul_derivative (F : R⟦X⟧) (k : ℕ) :
    coeff k ((1 + X) * d⁄dX F) = (k + 1) * coeff (k + 1) F + k * coeff k F := by
  rw [add_mul, one_mul, map_add, coeff_derivative]
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- **Uniqueness for `(1 + X) F' = c F`.** -/
theorem eq_of_ode {c : R} {F G : R⟦X⟧} (hF : (1 + X) * d⁄dX F = C c * F)
    (hG : (1 + X) * d⁄dX G = C c * G) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have eF := congrArg (coeff k) hF
    have eG := congrArg (coeff k) hG
    rw [coeff_one_add_X_mul_derivative, coeff_C_mul] at eF eG
    have hk : (k + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    refine mul_left_cancel₀ hk ?_
    linear_combination eF - eG + (c - k) * ih

theorem binomialSeries_ode (r : R) :
    (1 + X) * d⁄dX (binomialSeries R r) = C r * binomialSeries R r := by
  ext k
  rw [coeff_one_add_X_mul_derivative, coeff_C_mul]
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  -- `(k+1) C(r,k+1) = r C(r-1,k)`, `k C(r,k) = r C(r-1,k-1)`, and Pascal
  have h1 := Ring.choose_smul_choose r (show 1 ≤ k + 1 by omega)
  simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul] at h1
  rcases k with _ | k
  · simp only [Ring.choose_zero_right, Nat.cast_zero, zero_add, one_mul, mul_one] at h1 ⊢
    push_cast at h1 ⊢; linear_combination h1
  · have h2 := Ring.choose_smul_choose r (show 1 ≤ k + 1 by omega)
    simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel,
      nsmul_eq_mul] at h2
    have h3 := Ring.choose_succ_succ (r - 1) k
    rw [sub_add_cancel] at h3
    push_cast at h1 h2 h3 ⊢
    linear_combination h1 + h2 - r * h3

/-- `(1 + X)^r` at `X (2 + X)` is `(1 + X)^(2r)`. -/
theorem binomialSeries_subst (r : R) :
    (binomialSeries R r).subst (X * (C 2 + X) : R⟦X⟧) = binomialSeries R (2 * r) := by
  have hs : HasSubst (X * (C 2 + X) : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  refine eq_of_ode (c := 2 * r) ?_ (binomialSeries_ode _) ?_
  · have e := congrArg (fun F => F.subst (X * (C 2 + X) : R⟦X⟧)) (binomialSeries_ode r)
    simp only [subst_mul hs, subst_add hs, subst_X hs] at e
    have hone : (1 : R⟦X⟧).subst (X * (C 2 + X) : R⟦X⟧) = 1 := by
      rw [← coe_substAlgHom hs, map_one]
    have hC : (C r : R⟦X⟧).subst (X * (C 2 + X) : R⟦X⟧) = C r := by
      rw [show (C r : R⟦X⟧) = r • (1 : R⟦X⟧) by rw [smul_eq_C_mul, mul_one], subst_smul hs, hone,
        smul_eq_C_mul, mul_one]
    rw [hone, hC] at e
    rw [derivative_subst hs]
    have hd : d⁄dX (X * (C 2 + X) : R⟦X⟧) = C 2 * (1 + X) := by
      rw [Derivation.leibniz, derivative_X, map_add, derivative_C, derivative_X]
      simp only [smul_eq_mul, map_ofNat]; ring
    rw [hd, map_mul]
    calc (1 + X) * ((d⁄dX (binomialSeries R r)).subst (X * (C 2 + X) : R⟦X⟧) * (C 2 * (1 + X)))
        = C 2 * ((1 + X * (C 2 + X)) *
            (d⁄dX (binomialSeries R r)).subst (X * (C 2 + X) : R⟦X⟧)) := by
          rw [show (C 2 : R⟦X⟧) = 2 from map_ofNat C 2]; ring
      _ = _ := by rw [e]; ring
  · change MvPowerSeries.constantCoeff _ = _
    rw [constantCoeff_subst_of_constantCoeff_zero
      (show constantCoeff (X * (C 2 + X) : R⟦X⟧) = 0 by simp)]
    simp

end PowerSeries
