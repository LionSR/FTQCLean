/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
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

/-- Adding a single entry to a vector updates it at that entry. -/
theorem add_single_eq_update {ι : Type*} [DecidableEq ι] (f : ι → F2) (a : ι) (c : F2) :
    f + Pi.single a c = Function.update f a (f a + c) := by
  funext r
  by_cases hr : r = a
  · subst hr
    simp
  · simp [hr]

/-- A sum over the words that agree with `u` outside `x` is a sum over the value at `x`. -/
theorem sum_ite_agree {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M] (x : κ)
    (u : κ → F2) (f : (κ → F2) → M) :
    ∑ u', (if ∀ k, k ≠ x → u' k = u k then f u' else 0) =
      ∑ a, f (Function.update u x a) := by
  have e : Finset.univ.filter (fun u' : κ → F2 => ∀ k, k ≠ x → u' k = u k) =
      Finset.univ.image (Function.update u x) := by
    ext u'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨u' x, funext fun k => ?_⟩
      by_cases hk : k = x
      · subst hk
        simp
      · simp [hk, h k hk]
    · rintro ⟨a, rfl⟩ k hk
      simp [hk]
  rw [← Finset.sum_filter, e,
    Finset.sum_image fun a _ b _ h => Function.update_injective u x h]

end F2

/-- Overwriting a word on the image of an injective map by its own values there does nothing. -/
theorem _root_.Function.Injective.extend_comp_self {α β γ : Type*} {j : α → β}
    (hj : Function.Injective j) (y : β → γ) : Function.extend j (y ∘ j) y = y := by
  funext q
  by_cases h : ∃ a, j a = q
  · obtain ⟨a, rfl⟩ := h
    rw [hj.extend_apply, Function.comp_apply]
  · rw [Function.extend_apply' _ _ _ h]
