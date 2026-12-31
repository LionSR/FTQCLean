/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Basic

/-!
# The three elements of `Fin 3`

## Main statements

* `Fin.eq_zero_or_one_or_two`: an element of `Fin 3` is `0`, `1` or `2`.
-/

/-- An element of `Fin 3` is `0`, `1` or `2`. -/
theorem Fin.eq_zero_or_one_or_two (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  omega
