/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Remainder

/-!
# A polynomial-time transcendental scalar
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem series_scale (k : ℕ) :
    ((k + (k + 4) : ℕ) + 2 : ℝ) * radius (k + (k + 4)) ≤ radius k := by
  have ha : ((k + (k + 4) : ℕ) + 2 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 4 = k + 4 + 1 by omega, pow_succ]
      push_cast at ih ⊢
      linarith
  apply (mul_le_mul_of_nonneg_right ha (radius_pos _).le).trans
  rw [radius_add, mul_left_comm, radius_cancel, mul_one]

theorem seriesDigit_value (k : ℕ) :
    dyad k (seriesDigit k) = ((radius k * (seriesBits k (k + 1) : ℝ) : ℝ) : ℂ) := by
  rw [dyad, Complex.ofReal_mul]
  congr 1
  apply Complex.ext
  · simp [seriesDigit, Digit.value, Signed.value]
  simp [seriesDigit, Digit.value, Signed.value]

theorem liouville_poly : PolyNumber (liouvilleNumber 2 : ℂ) := by
  have h := Fast.identity unary
  have hs : Fast unary unary (fun k => k + (k + 4)) :=
    Fast₂.add.comp h (Fast₂.add.comp h (Fast.const 4))
  refine ⟨_, rescale_fast h hs (seriesDigit_fast.comp hs), fun k => ?_⟩
  apply rescale_to
  rw [seriesDigit_value, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (series_error _).trans (series_scale k)

theorem liouville_transcendental : ¬IsAlgebraic ℤ (liouvilleNumber 2 : ℂ) := by
  intro h
  have ht := transcendental_liouvilleNumber (m := 2) le_rfl
  rw [Nat.cast_ofNat] at ht
  exact ht (cast_algebraic.mp h)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
