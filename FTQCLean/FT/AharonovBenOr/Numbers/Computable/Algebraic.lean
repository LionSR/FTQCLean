/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Ring

/-!
# All algebraic numbers have polynomial-time dyadic names
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem PolyNumber.algebraic (h : IsAlgebraic ℤ z) : PolyNumber z := by
  obtain ⟨m, hm⟩ := shift_error ‖z‖
  have hr : ‖(radius m : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_pos _).le, mul_comm]
    simpa only [Nat.zero_add, radius_zero] using hm 0
  have ha : IsAlgebraic ℤ (radius m : ℂ) := by
    have hc : IsAlgebraic ℤ (2 : ℂ) := by
      rw [← one_add_one_eq_two]
      exact isAlgebraic_one.add isAlgebraic_one
    simpa only [radius, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
      using (hc.pow m).inv
  have hh := (two.pow m).mul (of_algebraic_small (ha.mul h) hr)
  have he : (2 : ℂ) ^ m * (radius m : ℂ) = 1 := by exact_mod_cast radius_cancel m
  rw [← mul_assoc, he, one_mul] at hh
  exact hh

theorem PolyNumber.sum {I : Type} {f : I → ℂ} (s : Finset I)
    (h : ∀ i, PolyNumber (f i)) : PolyNumber (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem PolyNumber.prod {I : Type} {f : I → ℂ} (s : Finset I)
    (h : ∀ i, PolyNumber (f i)) : PolyNumber (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i).mul ih

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
