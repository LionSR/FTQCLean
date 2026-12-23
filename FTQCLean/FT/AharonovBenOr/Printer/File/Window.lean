/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Volume

/-!
# Both endpoints of the dyadic depth interval
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

theorem target_formula (b c k v : ℕ) :
    Real.log (reserve c k v / 2 / 2 / ((b : ℝ) + 1)) / Real.log (1 / 2) =
      ((scale c k v : ℝ) + (Real.log 2 + Real.log ((b : ℝ) + 1) -
        Real.log ((v : ℝ) + 1))) / Real.log 2 := by
  have hp := reserve_pos c k v
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num),
    Real.log_div hp.ne' (by norm_num), reserve_log, Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub, div_neg]
  ring

theorem target_window (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    (scale c k v : ℝ) < logTarget b (reserve c k v / 2 / 2) ∧
    logTarget b (reserve c k v / 2 / 2) ≤ 2 * scale c k v := by
  rw [logTarget, target_formula]
  have hn : 4 ≤ (scale c k v : ℝ) := by
    linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) v.size, Nat.cast_nonneg (α := ℝ) c]
  have ht : (5 : ℝ) / 8 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · apply lt_max_of_lt_right
    rw [lt_div_iff₀ hp]
    have hv : 0 ≤ Real.log ((b : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hl := mul_lt_mul_of_pos_left hu (by linarith : 0 < (scale c k v : ℝ))
    linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) c, log_width v]
  refine max_le (by linarith) ?_
  rw [div_le_iff₀ hp]
  have hl := mul_lt_mul_of_pos_left ht (by linarith : 0 < (scale c k v : ℝ))
  linarith [translation_log hc hb]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
