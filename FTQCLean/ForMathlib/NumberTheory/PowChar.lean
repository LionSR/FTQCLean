/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The powers of a root of unity on `ZMod q`

`ZMod.powChar ζ` is the function `a ↦ ζ ^ a.val` on `ZMod q`. For `ζ ^ q = 1` it is an additive
character. It takes no proof as an argument, unlike Mathlib's `AddChar.zmodChar`.
-/

namespace ZMod

variable {q : ℕ}

/-- The function `a ↦ ζ ^ a.val` on `ZMod q`: an additive character for `ζ ^ q = 1`. -/
noncomputable def powChar (ζ : ℂ) (a : ZMod q) : ℂ := ζ ^ a.val

@[simp] theorem powChar_zero (ζ : ℂ) : powChar ζ (0 : ZMod q) = 1 := by simp [powChar]

theorem powChar_add [NeZero q] {ζ : ℂ} (hζ : ζ ^ q = 1) (a b : ZMod q) :
    powChar ζ (a + b) = powChar ζ a * powChar ζ b := by
  rw [powChar, powChar, powChar, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hζ, one_pow, mul_one]

end ZMod
