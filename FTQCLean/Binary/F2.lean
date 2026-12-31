/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming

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
* `F2.sum_eq`: a sum over a bit has two terms.
* `F2.neg_one_pow_val_add`: `(-1) ^ (a + b) = (-1) ^ a (-1) ^ b` for bits.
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

/-- Two binary vectors have sum zero if and only if they are equal. -/
theorem vec_add_eq_zero_iff {ι : Type*} {a b : ι → F2} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, show -b = b from funext fun j => neg_eq (b j)]

/-- Adding a binary vector twice changes nothing. -/
theorem vec_add_add_cancel {ι : Type*} (a b : ι → F2) : a + b + b = a := by
  rw [add_assoc, vec_add_self, add_zero]

/-- Subtraction of binary vectors is addition. -/
theorem vec_sub_eq_add {ι : Type*} (a b : ι → F2) : a - b = a + b := by
  rw [sub_eq_add_neg, show -b = b from funext fun j => neg_eq (b j)]

/-- An element of `F2` is zero or one. -/
theorem eq_zero_or_eq_one (a : F2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- An element of `F2` different from zero is one. -/
theorem eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 :=
  (eq_zero_or_eq_one a).resolve_left h

/-- A sum over `F2` has two terms. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The sign `(-1) ^ a` of a bit `a` takes sums to products. -/
theorem neg_one_pow_val_add {R : Type*} [Monoid R] [HasDistribNeg R] (a b : F2) :
    (-1 : R) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 2, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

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

/-- The support of a binary vector `f : ι → F2`: the finset of coordinates where `f` is nonzero. -/
def support [Fintype ι] (f : ι → F2) : Finset ι :=
  Finset.univ.filter fun i => f i ≠ 0

@[simp]
theorem mem_support [Fintype ι] {f : ι → F2} {i : ι} : i ∈ support f ↔ f i ≠ 0 := by
  simp [support]

@[simp]
theorem card_support [Fintype ι] (f : ι → F2) : (support f).card = hammingNorm f :=
  rfl

/-- The indicator vector `ι → F2` of a finset `S : Finset ι`. -/
def indicator [DecidableEq ι] (S : Finset ι) : ι → F2 :=
  fun i => if i ∈ S then 1 else 0

@[simp]
theorem indicator_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    indicator S i = if i ∈ S then 1 else 0 :=
  rfl

/-- The value of a product of bits is the product of the values. -/
theorem val_mul (a b : F2) : (a * b).val = a.val * b.val := by
  revert a b; decide

/-- A sum of two binary vectors equals a third exactly when the first is the sum of the third
and the second. -/
theorem vec_add_eq_iff {ι : Type*} (a b c : ι → F2) : a + b = c ↔ a = c + b := by
  constructor <;> rintro rfl <;> rw [vec_add_add_cancel]

/-- The Hamming weight of a binary word is the sum of the values of its bits. -/
theorem hammingNorm_eq_sum_val {ι : Type*} [Fintype ι] (x : ι → F2) :
    hammingNorm x = ∑ i, (x i).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_zero_or_eq_one (x i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- Modulo two, the Hamming weight of a binary word is the sum of its bits. -/
theorem natCast_hammingNorm {ι : Type*} [Fintype ι] (x : ι → F2) :
    (hammingNorm x : F2) = ∑ i, x i := by
  rw [hammingNorm_eq_sum_val, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => ZMod.natCast_zmod_val (x i)

/-- The Hamming weight of a word on a disjoint union is the sum of the two weights. -/
theorem hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (f : α → F2) (g : β → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

end F2
