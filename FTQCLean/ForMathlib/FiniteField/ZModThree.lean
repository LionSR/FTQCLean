/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The three elements of `ZMod 3`
-/

/-- Every element of `ZMod 3` is `0`, `1` or `2`. -/
theorem ZMod.eq_zero_or_one_or_two (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

/-- A sum over `ZMod 3` has three terms. -/
theorem ZMod.sum_univ_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three fun i : Fin 3 ↦ f i
