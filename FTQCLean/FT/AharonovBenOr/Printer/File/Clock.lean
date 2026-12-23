/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Tolerance

/-!
# The gate clock and size budget use the exact chosen bit count
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

theorem reserve_tolerance (c k v : ℕ) :
    Entrance.tolerance v (reserve c k v) = 2 * Real.exp (-(scale c k v : ℝ)) := by
  have h : reserve c k v / ((v : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [reserve_half c k v, Nat.cast_nonneg (α := ℝ) v]
  rw [Entrance.tolerance, sourceTolerance, min_eq_left h, div_eq_iff (by positivity),
    reserve]
  ring

theorem reserve_digits (c k v : ℕ) :
    Entrance.digits v (reserve c k v) = scale c k v + 1 := by
  have he : 2 / (2 * Real.exp (-(scale c k v : ℝ))) = Real.exp (scale c k v) := by
    rw [Real.exp_neg, div_eq_iff (by positivity)]
    field_simp
  rw [Entrance.digits, Program.bits, reserve_tolerance, he, Real.log_exp, Nat.ceil_natCast]

theorem reserve_bits (c k v : ℕ) :
    localBits v (reserve c k v) = localPrecision c k v := by
  have h := bits_eq v (reserve c k v)
  rw [reserve_digits] at h
  unfold localPrecision
  omega

theorem reserve_volume {N : ℕ}
    (h : N ≤ v * Entrance.factor w d v (reserve c k v)) :
    7 * N ≤ v * (Entrance.price w * (scale c k v + 1) ^ d) := by
  have hu := Entrance.scale_bound h
  rw [Entrance.scale, reserve_digits] at hu
  exact hu

def installation (w d : ℕ) := 2 * (2 * Entrance.price w + 16 * d ^ 2)

theorem volume_le (h : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    ((b : ℝ) + 1) / ((v : ℝ) + 1) ≤
      (Entrance.price w : ℝ) * (scale c k v + (1 : ℝ)) ^ d := by
  have hp : 0 < Entrance.price w * (scale c k v + 1) ^ d :=
    Nat.mul_pos (Entrance.price_pos _) (pow_pos (Nat.succ_pos _) _)
  rw [div_le_iff₀ (by positivity), mul_comm _ ((v : ℝ) + 1)]
  rw [add_mul, one_mul]
  exact_mod_cast Nat.add_le_add h (show 1 ≤ _ from hp)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
