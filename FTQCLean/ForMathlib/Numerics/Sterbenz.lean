/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Sterbenz's lemma

Fix a radix `β ≥ 2` and a precision `p`. A real number is *representable* if it is
`m · β^e` with integers `m, e` and `|m| < β^p` (a floating-point format with unbounded
exponent range).

* `neg_mem`, `mul_zpow_mem` : representable numbers are closed under negation and scaling by
  powers of `β`;
* `add_mem_of_exp` : a sum of two numbers with the same exponent is representable if it is
  small enough;
* `sterbenz` (**Sterbenz's lemma**): if `x, y` are representable and `y / 2 ≤ x ≤ 2 y`, then
  `x - y` is representable, so floating-point subtraction of nearby numbers is exact.
-/

namespace Sterbenz

variable (β p : ℕ)

/-- `x` is representable in radix `β` with `p` digits. -/
def Repr (x : ℝ) : Prop := ∃ m e : ℤ, |(m : ℝ)| < (β : ℝ) ^ p ∧ x = m * (β : ℝ) ^ e

variable {β p}

/-- `0` is representable. -/
theorem zero_mem (hβ : 2 ≤ β) : Repr β p 0 :=
  ⟨0, 0, by simpa using pow_pos (by exact_mod_cast (by omega : 0 < β) : (0 : ℝ) < β) p, by simp⟩

/-- Representable numbers are closed under negation. -/
theorem neg_mem {x : ℝ} (hx : Repr β p x) : Repr β p (-x) := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  exact ⟨-m, e, by simpa using hm, by push_cast; ring⟩

/-- Representable numbers are closed under scaling by powers of the radix. -/
theorem mul_zpow_mem {x : ℝ} (hx : Repr β p x) (k : ℤ) (hβ : 2 ≤ β) :
    Repr β p (x * (β : ℝ) ^ k) := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
  exact ⟨m, e + k, hm, by rw [zpow_add₀ hβ0]; ring⟩

/-- Numbers `m β^e` with the same exponent: the sum is representable when `|m + m'| < β^p`. -/
theorem add_mem_of_exp {m m' e : ℤ} (h : |((m + m' : ℤ) : ℝ)| < (β : ℝ) ^ p) :
    Repr β p (m * (β : ℝ) ^ e + m' * (β : ℝ) ^ e) :=
  ⟨m + m', e, h, by push_cast; ring⟩

/-- The key estimate behind Sterbenz: `|x - y| ≤ min x y` when `y / 2 ≤ x ≤ 2 y`. -/
theorem abs_sub_le_of_half {x y : ℝ} (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) :
    |x - y| ≤ x ∧ |x - y| ≤ y := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **Sterbenz's lemma.** -/
theorem sterbenz (hβ : 2 ≤ β) {x y : ℝ} (hx : Repr β p x) (hy : Repr β p y)
    (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) : Repr β p (x - y) := by
  obtain ⟨mx, ex, hmx, rfl⟩ := hx
  obtain ⟨my, ey, hmy, rfl⟩ := hy
  have hβ1 : (1 : ℝ) < β := by exact_mod_cast (by omega : 1 < β)
  have hβp : (0 : ℝ) < β := by linarith
  have hβ0 : (β : ℝ) ≠ 0 := hβp.ne'
  have hbound := abs_sub_le_of_half h1 h2
  rcases le_total ex ey with hle | hle
  · -- common exponent `ex`
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ey = ex + d := ⟨(ey - ex).toNat, by omega⟩
    refine ⟨mx - my * (β : ℤ) ^ d, ex, ?_, ?_⟩
    · have hxy : (mx : ℝ) * (β : ℝ) ^ ex - my * (β : ℝ) ^ ey =
          ((mx - my * (β : ℤ) ^ d : ℤ) : ℝ) * (β : ℝ) ^ ex := by
        rw [hd, zpow_add₀ hβ0, zpow_natCast]; push_cast; ring
      have h := hbound.1
      rw [hxy, abs_mul, abs_of_pos (zpow_pos hβp ex)] at h
      have h' : |((mx - my * (β : ℤ) ^ d : ℤ) : ℝ)| ≤ |(mx : ℝ)| := by
        have hpos := zpow_pos hβp ex
        have := le_abs_self ((mx : ℝ) * (β : ℝ) ^ ex)
        rw [abs_mul, abs_of_pos hpos] at this
        exact le_of_mul_le_mul_right (h.trans this) hpos
      exact h'.trans_lt hmx
    · rw [hd, zpow_add₀ hβ0, zpow_natCast]; push_cast; ring
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, ex = ey + d := ⟨(ex - ey).toNat, by omega⟩
    refine ⟨mx * (β : ℤ) ^ d - my, ey, ?_, ?_⟩
    · have hxy : (mx : ℝ) * (β : ℝ) ^ ex - my * (β : ℝ) ^ ey =
          ((mx * (β : ℤ) ^ d - my : ℤ) : ℝ) * (β : ℝ) ^ ey := by
        rw [hd, zpow_add₀ hβ0, zpow_natCast]; push_cast; ring
      have h := hbound.2
      rw [hxy, abs_mul, abs_of_pos (zpow_pos hβp ey)] at h
      have h' : |((mx * (β : ℤ) ^ d - my : ℤ) : ℝ)| ≤ |(my : ℝ)| := by
        have hpos := zpow_pos hβp ey
        have := le_abs_self ((my : ℝ) * (β : ℝ) ^ ey)
        rw [abs_mul, abs_of_pos hpos] at this
        exact le_of_mul_le_mul_right (h.trans this) hpos
      exact h'.trans_lt hmy
    · rw [hd, zpow_add₀ hβ0, zpow_natCast]; push_cast; ring

end Sterbenz
