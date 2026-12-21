/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicMachineBound

/-!
# Physical clock and size are polylogarithmic in volume divided by error
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Entrance Program

variable {v : ℕ} {ε : ℝ}

theorem digit_bound (hv : 0 < v) : (v.size : ℝ) ≤ 2 * Real.log v + 1 := by
  have h := Nat.lt_size.mp (show v.size - 1 < v.size by
    have := Nat.size_pos.mpr hv
    omega)
  have h' : (2 : ℝ) ^ (v.size - 1) ≤ v := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Nat.cast_sub (Nat.size_pos.mpr hv), Nat.cast_one] at he
  have hh : 1 ≤ (v.size : ℝ) := by exact_mod_cast Nat.size_pos.mpr hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr Real.log_two_gt_d9.le)]

theorem precision_bound (hv : 0 < v) (hp : 0 < ε) :
    (↑(bitCount (request ε) v + 1) : ℝ) ≤ 20 * logSize v ε := by
  let e := min ε (1 / 2)
  have he : 0 < e := lt_min hp (by norm_num)
  have he₂ : e ≤ 1 / 2 := min_le_right _ _
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hlu : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hlv : Real.log v ≤ Real.log (v / e) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ he).mpr
      (mul_le_of_le_one_right (by positivity) (by linarith)))
  have he' : Real.log (2 / e) ≤ Real.log 2 + Real.log (v / e) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← mul_div_assoc]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) he.le)
  have hb : (Program.bits ε : ℝ) ≤ Real.log (2 / e) + 2 := by
    apply (Nat.cast_le.mpr (bits_le he (min_le_left _ _))).trans
    rw [Program.bits, Nat.cast_add, Nat.cast_one]
    have hle := Real.log_nonneg ((le_div_iff₀ he).mpr (show 1 * e ≤ 2 by linarith))
    linarith [Nat.ceil_lt_add_one hle]
  change (↑(2 * Program.bits ε + v.size + 1 : ℕ) : ℝ) ≤ 20 * Real.log (v / e)
  push_cast
  linarith [digit_bound hv, Real.log_two_gt_d9]

theorem duration_bound (w d : ℕ) (hv : 0 < v) (hp : 0 < ε) :
    (duration w d (request ε) v : ℝ) ≤ (w : ℝ) * (20 * logSize v ε) ^ d := by
  rw [duration, clock, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (precision_bound hv hp) d) (by positivity)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
