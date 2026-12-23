/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Digits
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Algebraic real and imaginary parts and their signed registers
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open scoped ComplexConjugate

theorem cast_algebraic {x : ℝ} : IsAlgebraic ℤ (x : ℂ) ↔ IsAlgebraic ℤ x :=
  isAlgebraic_algebraMap_iff (S := ℝ) (A := ℂ) Complex.ofReal_injective

theorem conj_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ (conj z) :=
  hz.algHom (Complex.conjAe.toAlgHom.restrictScalars ℤ)

theorem i_algebraic : IsAlgebraic ℤ Complex.I := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

theorem half_algebraic : IsAlgebraic ℤ ((2 : ℂ)⁻¹) :=
  (show IsAlgebraic ℤ (2 : ℂ) by
    rw [← one_add_one_eq_two]
    exact isAlgebraic_one.add isAlgebraic_one).inv

theorem re_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.re := by
  have h := (hz.add (conj_algebraic hz)).mul half_algebraic
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (2 : ℂ), mul_assoc,
    mul_inv_cancel₀ (by norm_num), mul_one] at h
  exact cast_algebraic.mp h

theorem im_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.im := by
  have h := re_algebraic (hz.mul i_algebraic.neg)
  simpa using h

theorem trunc_signed {x : ℝ} (hx : IsAlgebraic ℤ x) (hu : x ≤ 1) :
    Fast unary binary (trunc x) := by
  rcases le_total 0 x with hl | hl
  · exact trunc_fast hx hl hu
  apply (Fast.const (b := binary) 0).of_eq
  intro k
  exact (Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)).symm

theorem round_fast {x : ℝ} (hx : IsAlgebraic ℤ x) (hu : |x| ≤ 1) :
    Fast unary signed fun k => round ((2 : ℝ) ^ k * x) := by
  apply ((trunc_signed hx (le_trans (le_abs_self _) hu)).pair
    (trunc_signed hx.neg ((neg_le_abs x).trans hu))).of_eq
  intro k
  simp only [round, trunc, mul_neg]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
