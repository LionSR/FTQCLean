/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Integer

/-!
# Gaussian integers in the entry oracle

The component test is sufficient for a complex error at most
twice its threshold. A complex error within the threshold always
passes both components.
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

def Digit.value (z : Digit) : ℂ := ⟨Signed.value z.1, Signed.value z.2⟩

theorem digit_zero : Digit.value 0 = 0 := by
  apply Complex.ext <;> exact signed_zero

theorem digit_add (x y : Digit) :
    Digit.value (x + y) = Digit.value x + Digit.value y := by
  apply Complex.ext
  · exact signed_add x.1 y.1
  exact signed_add x.2 y.2

theorem digit_times (x y : Digit) :
    Digit.value (Digit.times x y) = Digit.value x * Digit.value y := by
  apply Complex.ext
  · simp only [Digit.value, Digit.times, signed_add, signed_swap, signed_times,
      Complex.mul_re, sub_eq_add_neg]
  simp only [Digit.value, Digit.times, signed_add, signed_times, Complex.mul_im]

theorem digit_sum {I : Type} (s : Finset I) (f : I → Digit) :
    Digit.value (∑ i ∈ s, f i) = ∑ i ∈ s, Digit.value (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, digit_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, digit_add, ih]

theorem digit_cut (x : Digit) (p : ℕ) (hq : 0 < k) :
    ‖Digit.value (Digit.cut p k x) - ((p / (k : ℝ) : ℝ) : ℂ) * Digit.value x‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Digit.value, Digit.cut, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact (add_le_add (signed_cut _ _ hq) (signed_cut _ _ hq)).trans_eq (one_add_one_eq_two)

theorem close_of_norm {x y : Digit} {t : ℕ} (h : ‖Digit.value x - Digit.value y‖ ≤ t) :
    Digit.close t x y = true := by
  rw [Digit.close, Bool.and_eq_true, signed_close, signed_close]
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

theorem norm_of_close {x y : Digit} {t : ℕ} (h : Digit.close t x y = true) :
    ‖Digit.value x - Digit.value y‖ ≤ 2 * t := by
  rw [Digit.close, Bool.and_eq_true, signed_close, signed_close] at h
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)

end

end FTQCLean.AharonovBenOr.FinitePrecision
