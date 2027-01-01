/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.ZMod.Basic

/-!
# Elementary facts on natural numbers and residues

## Main definitions

* `Nat.nz`: `0` for `0`, and `1` otherwise.
* `Nat.xorPair`: the componentwise exclusive or of two pairs of numbers.

## Main statements

* `Nat.mul_add_lt_of_lt`, `Nat.eq_of_mul_add_eq`: mixed radix numbers with a bounded last digit.
* `ZMod.one_ne_zero_of_two_le`: `1 ≠ 0` modulo `m` for `2 ≤ m`.
-/

namespace Nat

/-- `0` for `0`, `1` otherwise. -/
def nz (x : ℕ) : ℕ :=
  if x = 0 then 0 else 1

/-- The componentwise exclusive or. -/
def xorPair (s t : ℕ × ℕ) : ℕ × ℕ := (s.1 ^^^ t.1, s.2 ^^^ t.2)

theorem mul_add_lt_of_lt {K u a x y : ℕ} (hx : x < K) (h : u < a) : K * u + x < K * a + y := by
  have : K * (u + 1) ≤ K * a := Nat.mul_le_mul_left _ h
  rw [mul_add, mul_one] at this
  omega

theorem eq_of_mul_add_eq {K u a x y : ℕ} (hx : x < K) (hy : y < K)
    (h : K * u + x = K * a + y) :
    u = a ∧ x = y := by
  rcases lt_trichotomy u a with h' | rfl | h'
  · have := mul_add_lt_of_lt (y := y) hx h'; omega
  · omega
  · have := mul_add_lt_of_lt (y := x) hy h'; omega

end Nat

theorem ZMod.one_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : Fact (1 < m) := ⟨hm⟩
  exact one_ne_zero
