/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.FixedWidth

/-!
# Hardware comparison at any fixed target error

Decreasing independent loss from one third to one quarter changes the
capacity budget from `3k` to `2k` and halves the standard-deviation
scale of the additional physical cost.
-/

open Filter Real Capacity.Erasure FiniteCLT
open scoped Topology

namespace ErasureDispersionTests

theorem quarter (k : ℕ) : physicalDeviation k (1 / 4) = √(6 * k : ℝ) := by
  have he : 0 < 1 - 2 * (1 / 4 : ℝ) := by norm_num
  unfold physicalDeviation deviation
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),
    sq_sqrt (by norm_num),sq_sqrt he.le,sq_sqrt (by positivity)]
  ring

theorem third (k : ℕ) : physicalDeviation k (1 / 3) = 2 * √(6 * k : ℝ) := by
  have he : 0 < 1 - 2 * (1 / 3 : ℝ) := by norm_num
  unfold physicalDeviation deviation
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),
    sq_sqrt (by norm_num),sq_sqrt he.le,sq_sqrt (by positivity)]
  ring

/-- The number saved is `k + √(6k) z + o(√k)` at upper normal quantile `z`. -/
theorem savings {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun k : ℕ =>
      ((width k (1/3) ε : ℝ) - width k (1/4) ε - k) / √(6*k : ℝ))
      atTop (𝓝 (quantile ε)) := by
  have ha := width_limit (p := 1/3) (by norm_num) (by norm_num) he he'
  have hb := width_limit (p := 1/4) (by norm_num) (by norm_num) he he'
  have h := (ha.const_mul 2).sub hb
  rw [show 2 * quantile ε - quantile ε = quantile ε by ring] at h
  refine h.congr' <| Eventually.of_forall fun k => ?_
  rw [third,quarter]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end ErasureDispersionTests
