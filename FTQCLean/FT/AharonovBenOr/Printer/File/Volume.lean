/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Clock

/-!
# The logarithmic cost of the first translation fits the depth margin
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

theorem log_sqrt (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx
  have he := congrArg Real.log (Real.sq_sqrt hx.le)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  linarith [Real.log_le_sub_one_of_pos hs]

theorem log_overhead {p n d : ℝ} (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hn : 4 * (2 * (2 * p + 16 * d ^ 2) + 1) < n) :
    Real.log 2 + Real.log p + d * Real.log (n + 1) ≤ n / 4 := by
  have h : 1 ≤ n := by nlinarith [sq_nonneg d]
  have he := mul_le_mul_of_nonneg_left (log_sqrt (n + 1) (by linarith)) hd
  have hr : 2 * d * Real.sqrt (n + 1) ≤ (n + 1) / 16 + 16 * d ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (n + 1) - 16 * d), Real.sq_sqrt
      (show 0 ≤ n + 1 by linarith)]
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by linarith : 0 < p)]

theorem translation_log (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    Real.log 2 + Real.log ((b : ℝ) + 1) - Real.log ((v : ℝ) + 1) ≤
      (scale c k v : ℝ) / 4 := by
  have hp : (1 : ℝ) ≤ Entrance.price w := by exact_mod_cast Entrance.price_pos w
  have hc' : (c : ℝ) = 2 * (2 * Entrance.price w + 16 * (d : ℝ) ^ 2) := by
    rw [hc, installation]
    push_cast
    rfl
  have hh := log_overhead hp (Nat.cast_nonneg d)
    (show 4 * (2 * (2 * (Entrance.price w : ℝ) + 16 * (d : ℝ) ^ 2) + 1) <
      scale c k v by
      rw [← hc']
      linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) v.size])
  have he := Real.log_le_log (by positivity) (volume_le hb)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow] at he
  linarith

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
