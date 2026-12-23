/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Timing
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Period

/-!
# Matching the first approximation with an integer clock

The auxiliary tolerance is a real used only in the proof. It is
chosen so that the local logarithm is an integer and the required
power of two lies between two consecutive depth boundaries.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

def reserve (c k v : ℕ) := 2 * ((v : ℝ) + 1) * Real.exp (-(scale c k v : ℝ))

theorem scale_lower (c k v : ℕ) :
    4 * ((k : ℝ) + v.size + c + 1) < (scale c k v : ℝ) := by
  have hh : targetBits c k v < scale c k v := Nat.lt_size_self _
  unfold targetBits at hh
  exact_mod_cast hh

theorem reserve_pos (c k v : ℕ) : 0 < reserve c k v := by unfold reserve; positivity

theorem log_width (v : ℕ) : Real.log ((v : ℝ) + 1) ≤ v.size := by
  have h : (v : ℝ) + 1 ≤ 2 ^ v.size := by
    exact_mod_cast (show v + 1 ≤ 2 ^ v.size from Nat.lt_size_self v)
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem reserve_log (c k v : ℕ) :
    Real.log (reserve c k v) =
      Real.log 2 + Real.log ((v : ℝ) + 1) - scale c k v := by
  rw [reserve, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp, sub_eq_add_neg]

theorem reserve_le (c k v : ℕ) :
    reserve c k v ≤ FinitePrecision.radius (k + 1) := by
  apply (Real.log_le_log_iff (reserve_pos _ _ _) (FinitePrecision.radius_pos _)).mp
  rw [reserve_log, FinitePrecision.radius, Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have he : ((k : ℝ) + 1) * Real.log 2 ≤ k + 1 :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  linarith [log_width v, scale_lower c k v, Real.log_two_lt_d9,
    Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) v.size]

theorem reserve_half (c k v : ℕ) : reserve c k v ≤ 1 / 2 := by
  apply (reserve_le c k v).trans
  rw [FinitePrecision.radius_step]
  exact div_le_div_of_nonneg_right (FinitePrecision.radius_le_one _) (by norm_num)

theorem reserve_one (c k v : ℕ) : min (reserve c k v) 1 = reserve c k v :=
  min_eq_left ((reserve_half _ _ _).trans (by norm_num))

theorem reserve_accuracy (c v : ℕ) (he : 0 < ε) :
    2 * reserve c (Program.request ε) v ≤ ε := by
  have h := reserve_le c (Program.request ε) v
  rw [FinitePrecision.radius_step] at h
  linarith [Program.request_bound he, reserve_pos c (Program.request ε) v]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
