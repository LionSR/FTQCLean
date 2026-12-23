/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Series
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Liouville's series from above and below at a specified precision
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

open LiouvilleNumber

theorem term_error (k i : ℕ) :
    |radius k * (binaryTerm k i : ℝ) - 1 / 2 ^ i.factorial| ≤ radius k := by
  unfold binaryTerm
  split
  next h =>
    have he : radius k * ((2 ^ (k - i.factorial) : ℕ) : ℝ) = 1 / 2 ^ i.factorial := by
      rw [Nat.cast_pow, Nat.cast_ofNat, radius, pow_sub₀ _ (by norm_num) h]
      field_simp
    rw [he, sub_self, abs_zero]
    exact (radius_pos _).le
  next h =>
    rw [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [one_div]
    exact radius_anti (le_of_not_ge h)

theorem partial_error (k : ℕ) :
    |radius k * (seriesBits k (k + 1) : ℝ) - partialSum 2 k| ≤
      (k + 1 : ℝ) * radius k := by
  rw [seriesBits, Nat.cast_sum, Finset.mul_sum, partialSum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => term_error k i)).trans
  simp

theorem tail_error (k : ℕ) : remainder 2 k ≤ radius k := by
  have he := remainder_lt k (m := 2) le_rfl
  rw [← pow_mul, one_div] at he
  exact he.le.trans (radius_anti (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))

theorem series_error (k : ℕ) :
    |radius k * (seriesBits k (k + 1) : ℝ) - liouvilleNumber 2| ≤
      (k + 2 : ℝ) * radius k := by
  rw [← partialSum_add_remainder (show (1 : ℝ) < 2 by norm_num) k, ← sub_sub]
  rw [sub_eq_add_neg _ (remainder _ _)]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  rw [abs_of_pos (remainder_pos (by norm_num) k)]
  exact (add_le_add (partial_error k) (tail_error k)).trans_eq (by ring)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
