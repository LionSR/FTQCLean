/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The field with two elements

`F2` is the name this library uses for `ZMod 2`. Binary vectors are functions `ι → F2`; no
separate vector type is introduced.

Phases of Pauli operators are powers of `i`, stored as elements of `ZMod 4`. The sign
`(-1) ^ a` for a bit `a` is the power `i ^ (2a)`, which is the additive map `F2.toPhase`.

Source: Gottesman, Section 3.1 (phases of Pauli operators), Section 3.4.3 (binary vectors).

## Main definitions

* `F2`: the field `ZMod 2`.
* `F2.toPhase`: the additive map `F2 → ZMod 4` sending `1` to `2`.

## Main statements

* `F2.toPhase_injective`: the sign `(-1) ^ a` determines the bit `a`.
* `F2.sum_univ`: a sum over a bit has two terms.
* `F2.neg_one_pow_val_add`: `(-1) ^ (a + b) = (-1) ^ a (-1) ^ b` for bits.
* `F2.module_add_self`, `F2.module_neg_eq`, `F2.module_add_eq_zero_iff`: in a vector space over
  `F2`, such as the binary vectors, addition and subtraction agree.
-/

/-- The field with two elements, as `ZMod 2`. -/
abbrev F2 : Type := ZMod 2

namespace F2

/-- Every element of `F2` is its own negative. -/
theorem neg_eq (a : F2) : -a = a := by
  revert a; decide

/-- Adding an element of `F2` to itself gives zero. -/
theorem add_self (a : F2) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

/-- Adding a binary vector to itself gives zero. -/
theorem vec_add_self {ι : Type*} (a : ι → F2) : a + a = 0 :=
  funext fun j => add_self (a j)

/-- An element of `F2` is zero or one. -/
theorem eq_zero_or_eq_one (a : F2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- An element of `F2` different from zero is one. -/
theorem eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 :=
  (eq_zero_or_eq_one a).resolve_left h

/-- One of two bits with nonzero sum is nonzero. -/
theorem ne_zero_or_ne_zero_of_add_ne_zero {a b : F2} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  revert a b; decide

/-- An element of `F2` different from one is zero. -/
theorem eq_zero_of_ne_one {a : F2} (h : a ≠ 1) : a = 0 :=
  (eq_zero_or_eq_one a).resolve_right h

/-- A sum over a bit is the sum of its two terms. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The sign `(-1) ^ a` of a bit `a` takes sums to products. -/
theorem neg_one_pow_val_add {R : Type*} [Monoid R] [HasDistribNeg R] (a b : F2) :
    (-1 : R) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 2, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

/-! ### Vector spaces over the field with two elements -/

section Module

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- In a vector space over `F2` every vector added to itself gives zero. -/
theorem module_add_self (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-- In a vector space over `F2` every vector is its own negative. -/
theorem module_neg_eq (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_left (module_add_self v)

/-- In a vector space over `F2` subtraction is addition. -/
theorem module_sub_eq_add (a b : V) : a - b = a + b := by
  rw [sub_eq_add_neg, module_neg_eq]

/-- Adding the same vector twice changes nothing. -/
theorem module_add_add_cancel (a b : V) : a + b + b = a := by
  rw [add_assoc, module_add_self, add_zero]

/-- Adding the same vector before and after `b` leaves `b`. -/
theorem module_add_add_cancel_comm (a b : V) : a + b + a = b := by
  rw [add_comm a b, module_add_add_cancel]

/-- Adding `a` twice, the second time inside a sum, leaves the other summand. -/
theorem module_add_cancel_middle (a b : V) : a + (b + a) = b := by
  rw [← add_assoc, module_add_add_cancel_comm]

/-- In a vector space over `F2` two vectors with sum zero are equal. -/
theorem module_add_eq_zero_iff {a b : V} : a + b = 0 ↔ a = b := by
  rw [← module_sub_eq_add, sub_eq_zero]

/-- In a vector space over `F2` two vectors with sum zero are equal. -/
theorem module_eq_of_add_eq_zero {a b : V} (h : a + b = 0) : a = b :=
  module_add_eq_zero_iff.mp h

/-- In a vector space over `F2` a summand can be moved to the other side. -/
theorem module_add_eq_iff_eq_add (a b c : V) : a + b = c ↔ a = c + b := by
  rw [← module_sub_eq_add c b, eq_sub_iff_add_eq]

end Module

/-- The additive map `F2 → ZMod 4` sending `1` to `2`. A phase `i ^ k` is stored as
`k : ZMod 4`, so this map turns the bit `a` into the sign `(-1) ^ a = i ^ (2a)`. -/
def toPhase : F2 →+ ZMod 4 where
  toFun a := if a = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

@[simp] theorem toPhase_zero : toPhase 0 = 0 := rfl

@[simp] theorem toPhase_one : toPhase 1 = 2 := rfl

/-- The sign map is injective: `(-1) ^ a` determines the bit `a`. -/
theorem toPhase_injective : Function.Injective toPhase := by
  decide

@[simp] theorem toPhase_eq_zero {a : F2} : toPhase a = 0 ↔ a = 0 := by
  revert a; decide

/-- A sign is its own negative as a phase: `2a = -2a` in `ZMod 4`. -/
@[simp] theorem neg_toPhase (a : F2) : -toPhase a = toPhase a := by
  revert a; decide

/-- A sign squares to one: `2a + 2a = 0` in `ZMod 4`. -/
@[simp] theorem toPhase_add_self (a : F2) : toPhase a + toPhase a = 0 := by
  revert a; decide

end F2
