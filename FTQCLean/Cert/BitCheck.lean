/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Bitwise

/-!
# Finite checks on bits for the kernel

Tests on natural numbers read as sets of bits, written with the recursors and with the operations
on `ℕ` that the kernel evaluates directly. They certify the finite conditions of the flag schemes
(`FTQCLean.FT.Flag.Schedules.ScheduleCheck`).

## Main statements

* `BitCheck.of_allR`: a quantifier over a list from the recursor.
* `BitCheck.testBit_bitsOf`: a list of numbers as the set bits of one number.
-/

namespace BitCheck

/-! ### Quantifiers over lists -/

/-- `List.all` by the recursor, which the kernel evaluates faster. -/
def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

theorem of_allR {α : Type} {l : List α} {p : α → Bool} (h : allR l p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (p a && allR l p) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, ih h.2 x hx]

/-- The number of set bits of `x` below `w`, by the recursor. -/
def popR (x w : ℕ) : ℕ := Nat.rec 0 (fun k r => r + Nat.land 1 (Nat.shiftRight x k)) w

/-! ### Membership tests on bits -/

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

/-- The bit `x` of `C` is not set, written with operations the kernel evaluates directly. -/
def bitOff (C x : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0

theorem bitOff_eq (C x : ℕ) : bitOff C x = !C.testBit x := by
  change Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0 = !(Nat.land 1 (Nat.shiftRight C x) != 0)
  cases Nat.land 1 (Nat.shiftRight C x) <;> rfl

end BitCheck
