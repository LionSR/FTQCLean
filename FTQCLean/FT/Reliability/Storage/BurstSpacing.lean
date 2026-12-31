/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Iterating a restriction on the size of each burst

If n is the register width and r is the remaining value of n minus
twice the cumulative fault budget, the next decrement y will satisfy
64 n y³ ≤ 25 r⁴ until r is of order √n. Thus k−1 bursts leave at
least n/k³, in the range where this estimate can be iterated.
-/

namespace Reliability.ExactMemory.LocalFaults

variable {n r y k : ℝ}

/-- The recurrence needs no differentiation or rounding of the radius. -/
theorem spacing (hn : 0 < n) (hr : 0 ≤ r) (hu : r ≤ n)
    (hk : 1 ≤ k) (hi : n ≤ k ^ 3 * r) (hb : 64 * n * y ^ 3 ≤ 25 * r ^ 4) :
    n ≤ (k + 1) ^ 3 * (r - y) := by
  have hk' : 0 < k := by linarith
  rcases le_total (4 * n) ((k + 1) ^ 3 * r) with hh | hh
  · have hy : 4 * y ≤ 3 * r := by
      apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
      apply le_of_mul_le_mul_left _ hn
      linarith only [hb, mul_le_mul_of_nonneg_right hu (pow_nonneg hr 3),
        show 0 ≤ n * r ^ 3 by positivity]
    linarith only [hh, mul_le_mul_of_nonneg_left hy
      (show 0 ≤ (k + 1) ^ 3 by positivity)]
  have hy : 2 * (k + 1) * y ≤ 3 * r := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (k + 1) ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hh (pow_nonneg hr 3), show 0 ≤ n * r ^ 3 by positivity]
  have hc : 2 * k ^ 3 ≤ (2 * k - 1) * (k + 1) ^ 2 := by nlinarith
  linarith only [hi, mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_left hy (sq_nonneg (k + 1))]

/-- At the start of the kth burst the estimate on the previous radius
places it in the range of the ball estimate. -/
theorem spacing_range (hn : 0 < n) (hi : n ≤ k ^ 3 * r)
    (hs : 512 * k ^ 6 ≤ n) : 512 * n ≤ r ^ 2 := by
  have he := pow_le_pow_left₀ hn.le hi 2
  apply le_of_mul_le_mul_left _ hn
  linarith only [he, mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

end Reliability.ExactMemory.LocalFaults
