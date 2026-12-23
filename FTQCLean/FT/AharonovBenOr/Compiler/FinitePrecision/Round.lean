/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Precision

/-!
# Signed coordinates for the finite list of offsets

Truncating the real part and imaginary part toward zero
requires two naturals per coordinate. The bounds concern
these numerators and are independent of the scale index.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

def round (x : ℝ) : Signed := (⌊x⌋₊, ⌊-x⌋₊)

theorem round_error (x : ℝ) : |Signed.value (round x) - x| ≤ 1 := by
  rw [Signed.value, round]
  rw [abs_le]
  rcases le_total 0 x with h | h
  · simp only [Nat.floor_of_nonpos (neg_nonpos.mpr h), Nat.cast_zero, sub_zero]
    constructor <;> linarith [Nat.floor_le h, Nat.lt_floor_add_one x]
  simp only [Nat.floor_of_nonpos h, Nat.cast_zero, zero_sub]
  constructor <;> linarith [Nat.floor_le (neg_nonneg.mpr h), Nat.lt_floor_add_one (-x)]

def digit (z : ℂ) : Digit := (round z.re, round z.im)

theorem digit_error (z : ℂ) : ‖Digit.value (digit z) - z‖ ≤ 2 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (round_error z.re) (round_error z.im)).trans_eq one_add_one_eq_two)

abbrev Span (m : ℕ) := Fin (m + 1) × Fin (m + 1)

def signedPair (v : Span m) : Signed := (v.1.val, v.2.val)

theorem round_fits {x : ℝ} (hx : |x| ≤ m) :
    ∃ v : Span m, signedPair v = round x := by
  have h₁ : ⌊x⌋₊ ≤ m := Nat.floor_le_of_le ((le_abs_self _).trans hx)
  have h₂ : ⌊-x⌋₊ ≤ m := Nat.floor_le_of_le ((neg_le_abs _).trans hx)
  exact ⟨(⟨_, Nat.lt_succ_of_le h₁⟩, ⟨_, Nat.lt_succ_of_le h₂⟩), rfl⟩

theorem digit_fits {z : ℂ} (hz : ‖z‖ ≤ m) :
    ∃ w : Span m × Span m, (signedPair w.1, signedPair w.2) = digit z := by
  obtain ⟨u, hu⟩ := round_fits ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨v, hv⟩ := round_fits ((Complex.abs_im_le_norm z).trans hz)
  exact ⟨(u, v), Prod.ext hu hv⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
