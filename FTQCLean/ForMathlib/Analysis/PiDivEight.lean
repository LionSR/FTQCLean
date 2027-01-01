/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The squares of the cosine and sine of `π / 8`
-/

namespace Real

theorem cos_pi_div_eight_sq : cos (π / 8) ^ 2 = (2 + sqrt 2) / 4 := by
  have h := cos_two_mul (π / 8)
  rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four] at h
  linarith

theorem sin_pi_div_eight_sq : sin (π / 8) ^ 2 = (2 - sqrt 2) / 4 := by
  linarith [sin_sq_add_cos_sq (π / 8), cos_pi_div_eight_sq]

end Real
