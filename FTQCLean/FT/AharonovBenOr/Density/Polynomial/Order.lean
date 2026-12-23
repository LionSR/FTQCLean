/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ClosedSubgroupTangent
import Mathlib.Data.ZMod.Basic

/-!
# An infinite-order test from a rational two-reflection overlap

The trace recurrence on the moving plane has first coefficient
4/17 minus 2. Clearing the denominators leaves a sequence which
never vanishes modulo 17. A positive power cannot be the identity.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def numerator : ℕ → ℤ
  | 0 => 2
  | 1 => -30
  | n + 2 => -30 * numerator (n + 1) - 289 * numerator n

theorem numerator_nonzero : ∀ n : ℕ, (numerator n : ZMod 17) ≠ 0
  | 0 => by rw [numerator]; decide
  | 1 => by rw [numerator]; decide
  | n + 2 => by
    rw [numerator, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      show ((289 : ℤ) : ZMod 17) = 0 by decide, zero_mul, sub_zero]
    have hu : ∀ x : ZMod 17, x ≠ 0 → ((-30 : ℤ) : ZMod 17) * x ≠ 0 := by decide
    exact hu _ (numerator_nonzero (n + 1))

structure Orbit (s : ℕ → ℂ) : Prop where
  zero : s 0 = 2
  one : s 1 = 4 / 17 - 2
  next : ∀ n, s (n + 2) = (4 / 17 - 2) * s (n + 1) - s n

theorem Orbit.clear {s : ℕ → ℂ} (h : Orbit s) :
    ∀ n : ℕ, (numerator n : ℂ) = 17 ^ n * s n
  | 0 => by norm_num [numerator, h.zero]
  | 1 => by norm_num [numerator, h.one]
  | n + 2 => by
    rw [numerator, Int.cast_sub, Int.cast_mul, Int.cast_mul, h.clear (n + 1), h.clear n,
      h.next, pow_succ, pow_succ]
    push_cast
    ring

theorem Orbit.no_return {s : ℕ → ℂ} (h : Orbit s) (n : ℕ) (hn : 0 < n) :
    s n ≠ 2 := by
  intro he
  have ht := h.clear n
  rw [he] at ht
  have hz : numerator n = 17 ^ n * 2 := by exact_mod_cast ht
  apply numerator_nonzero n
  rw [hz, Int.cast_mul, Int.cast_pow, show ((17 : ℤ) : ZMod 17) = 0 by decide,
    zero_pow hn.ne', zero_mul]

end

end FTQCLean.AharonovBenOr.PolynomialDensity
