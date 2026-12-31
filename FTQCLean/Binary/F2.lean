/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Mul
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
* `F2.sign`: the sign `(-1) ^ a` of a bit, in any ring.
* `F2.boolSign`, `F2.boolSpin`: the two signs of a Boolean.
* `F2.ofBool`: a Boolean as a bit.
* `F2.ofNatBit`: a bit of a natural number as an element of `F2`.
* `F2.toBool`: a bit as a Boolean.
* `F2.parity`, `F2.EqOffRange`: the sum of the bits of a word, and agreement of two words outside
  the image of a map.
* `F2.cnotMap`: the action of the `CNOT` on binary words.
* `F2.support`, `F2.indicator`, `F2.restrict`: support, indicator and restriction of binary
  vectors.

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

/-- If a sum of two elements of `F2` is not zero, one of the summands is not zero. -/
theorem ne_zero_or_ne_zero_of_add {a b : F2} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by rw [hc.1, hc.2, add_zero])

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

/-- Over `F2` the two summands of a vector equation can be exchanged. -/
theorem vec_eq_add_comm {ι : Type*} (a b c : ι → F2) : a = b + c ↔ b = a + c := by
  constructor <;> rintro rfl <;> rw [vec_add_add_cancel]

/-- A coordinate of a sum of two bit vectors is nonzero only if one of the summands is. -/
theorem ne_zero_or_ne_zero_of_add_apply {ι : Type*} {a b : ι → F2} {i : ι} (h : (a + b) i ≠ 0) :
    a i ≠ 0 ∨ b i ≠ 0 :=
  ne_zero_or_ne_zero_of_add (by rwa [Pi.add_apply] at h)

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

/-- Adding one vector, another and the first again leaves the other. -/
theorem vec_add_add_cancel_left {ι : Type*} (a b : ι → F2) : a + b + a = b := by
  rw [add_comm a b, vec_add_add_cancel]

/-- The list of the two bits. -/
theorem univ_eq : (Finset.univ : Finset F2) = {0, 1} := by
  decide

/-- An element of `F2` different from one is zero. -/
theorem eq_zero_of_ne_one {a : F2} (h : a ≠ 1) : a = 0 :=
  (eq_zero_or_eq_one a).resolve_right h

/-- A bit is nonzero exactly when it is one. -/
theorem ne_zero_iff_eq_one {a : F2} : a ≠ 0 ↔ a = 1 := by
  revert a; decide

/-- Every bit is its own square. -/
theorem mul_self (a : F2) : a * a = a := by
  revert a; decide

/-- Two different bits have sum one. -/
theorem add_eq_one_of_ne {a b : F2} (h : a ≠ b) : a + b = 1 := by
  revert a b; decide

/-- A bit equals another or its complement. -/
theorem eq_or_eq_add_one (a b : F2) : a = b ∨ a = b + 1 := by
  revert a b; decide

/-- The indicator bit of `a ≠ 0` is `a`. -/
theorem ite_ne_zero (a : F2) : (if a ≠ 0 then (1 : F2) else 0) = a := by
  revert a; decide

/-- The indicator bits of two exclusive propositions add up to that of their disjunction. -/
theorem ite_add_ite_of_not_and {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    ((if P then 1 else 0) + (if Q then 1 else 0) : F2) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- A Boolean as a bit. -/
def ofBool (b : Bool) : F2 :=
  if b then 1 else 0

/-- Reading a bit as a Boolean and back gives the bit. -/
theorem ofBool_decide (x : F2) : ofBool (decide (x = 1)) = x := by
  revert x; decide

/-- A bit as a Boolean. -/
abbrev toBool (x : F2) : Bool := decide (x = 1)

@[simp] theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by cases b <;> decide

theorem toBool_add (x y : F2) : toBool (x + y) = (toBool x + toBool y) := by
  revert x y; decide

@[simp] theorem ofBool_false : ofBool false = 0 := rfl

@[simp] theorem ofBool_true : ofBool true = 1 := rfl

/-- The bit of an exclusive or is the sum of the bits. -/
@[simp] theorem ofBool_xor (a b : Bool) : ofBool (xor a b) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide

/-- The bit of a conjunction is the product of the bits. -/
theorem ofBool_and (a b : Bool) : ofBool (a && b) = ofBool a * ofBool b := by
  cases a <;> cases b <;> rfl

/-- The bit of a Boolean is nonzero exactly when the Boolean is true. -/
theorem ofBool_ne_zero_iff (a : Bool) : ofBool a ≠ 0 ↔ a = true := by
  cases a <;> decide

/-- A Boolean is determined by its bit. -/
theorem ofBool_injective : Function.Injective ofBool := by
  decide

/-- The sign `(-1) ^ a` times itself is one. -/
theorem neg_one_pow_val_mul_self {R : Type*} [Monoid R] [HasDistribNeg R] (a : F2) :
    (-1 : R) ^ a.val * (-1) ^ a.val = 1 := by
  rw [← neg_one_pow_val_add, add_self, ZMod.val_zero, pow_zero]

/-- Adding one to a bit changes the sign `(-1) ^ a`. -/
theorem neg_one_pow_val_add_one {R : Type*} [Ring R] (a : F2) :
    (-1 : R) ^ (a + 1).val = -(-1) ^ a.val := by
  rw [neg_one_pow_val_add, ZMod.val_one 2, pow_one, mul_neg_one]

/-- The sign of a sum of bits is the product of the signs. -/
theorem neg_one_pow_val_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → F2) :
    (-1 : R) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : R) ^ (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_val_add, ih]

/-- The sign of a dot product of binary vectors, coordinate by coordinate. -/
theorem neg_one_pow_val_dotProduct {R ι : Type*} [CommRing R] [Fintype ι] (x y : ι → F2) :
    (-1 : R) ^ (x ⬝ᵥ y).val = ∏ j, (-1 : R) ^ (x j * y j).val :=
  neg_one_pow_val_sum _ _

section Sign

variable {R : Type*} [Monoid R] [HasDistribNeg R]

variable (R) in
/-- The sign `(-1) ^ a` of a bit `a`, in the ring `R`. -/
def sign (a : F2) : R :=
  (-1) ^ a.val

@[simp] theorem sign_zero : sign R 0 = 1 :=
  pow_zero _

@[simp] theorem sign_one : sign R 1 = -1 :=
  pow_one _

/-- The sign takes sums of bits to products. -/
theorem sign_add (a b : F2) : sign R (a + b) = sign R a * sign R b :=
  neg_one_pow_val_add a b

/-- A sign squares to one. -/
@[simp] theorem sign_mul_self (a : F2) : sign R a * sign R a = 1 :=
  neg_one_pow_val_mul_self a

/-- The sign of a bit, by cases. -/
theorem sign_eq_ite (a : F2) : sign R a = if a = 0 then 1 else -1 := by
  rcases eq_zero_or_eq_one a with rfl | rfl
  · simp
  · rw [ite_eq_right one_ne_zero, sign_one]

/-- A sign is nonzero. -/
theorem sign_ne_zero {R : Type*} [Ring R] [Nontrivial R] (a : F2) : sign R a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (sign_mul_self a)

/-- The sign determines the bit when `2 ≠ 0`. -/
theorem sign_injective {R : Type*} [Ring R] [NeZero (2 : R)] : Function.Injective (sign R) := by
  have h2 : (-1 : R) ≠ 1 := fun h => two_ne_zero (α := R) <|
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  intro a b h
  rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
  · rfl
  · rw [sign_zero, sign_one] at h
    exact absurd h.symm h2
  · rw [sign_zero, sign_one] at h
    exact absurd h h2
  · rfl

/-- The sign of a sum of bits is the product of the signs. -/
theorem sign_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → F2) :
    sign R (∑ j ∈ s, f j) = ∏ j ∈ s, sign R (f j) :=
  neg_one_pow_val_sum s f

/-- The power `(-1) ^ a` of a bit is its sign. -/
theorem neg_one_pow_val_eq_sign {R : Type*} [Monoid R] [HasDistribNeg R] (a : F2) :
    (-1 : R) ^ a.val = sign R a :=
  rfl

/-- A sign has absolute value one. -/
theorem abs_sign {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (a : F2) :
    |sign R a| = 1 :=
  abs_neg_one_pow _

/-- A sign is real. -/
@[simp] theorem star_sign {R : Type*} [Ring R] [StarRing R] (a : F2) :
    star (sign R a) = sign R a := by
  rw [sign, star_pow, star_neg, star_one]

end Sign

/-- The sign of a Boolean, with `true` giving `-1`. -/
def boolSign (R : Type*) [One R] [Neg R] (b : Bool) : R :=
  if b then -1 else 1

/-- The sign of a Boolean squares to one. -/
theorem boolSign_mul_self {R : Type*} [Monoid R] [HasDistribNeg R] (b : Bool) :
    boolSign R b * boolSign R b = 1 := by
  cases b <;> simp [boolSign]

/-- The spin of a Boolean, with `true` giving `1`. -/
def boolSpin (R : Type*) [One R] [Neg R] (b : Bool) : R :=
  if b then 1 else -1

@[simp] theorem boolSpin_true (R : Type*) [One R] [Neg R] : boolSpin R true = 1 := rfl

@[simp] theorem boolSpin_false (R : Type*) [One R] [Neg R] : boolSpin R false = -1 := rfl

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

variable {ι : Type*}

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

@[simp]
theorem support_indicator [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    support (indicator S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem hammingNorm_indicator [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hammingNorm (indicator S) = S.card := by
  rw [← card_support, support_indicator]

@[simp]
theorem indicator_empty [DecidableEq ι] : indicator (∅ : Finset ι) = 0 := by
  funext i
  simp

/-- A binary vector is the indicator of its support. -/
@[simp]
theorem indicator_support [Fintype ι] [DecidableEq ι] (f : ι → F2) :
    indicator (support f) = f := by
  funext i
  obtain h | h := eq_zero_or_eq_one (f i) <;> simp [support, h]

theorem indicator_injective [DecidableEq ι] :
    Function.Injective (indicator : Finset ι → ι → F2) := by
  intro s t he
  ext j
  have hh := congrFun he j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

/-- The indicators of disjoint sets add to the indicator of their union. -/
theorem indicator_add_of_disjoint [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) :
    indicator s + indicator t = indicator (s ∪ t) := by
  funext j
  by_cases hs : j ∈ s
  · simp [hs, Finset.disjoint_left.mp h hs]
  simp [hs]

/-- The indicator of a symmetric difference is the sum of the indicators. -/
theorem indicator_symmDiff [DecidableEq ι] (s t : Finset ι) :
    indicator (symmDiff s t) = indicator s + indicator t := by
  funext i
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [Finset.mem_symmDiff, h1, h2, add_self]

/-- The indicator of a union of pairwise disjoint sets is the sum of the indicators. -/
theorem indicator_biUnion {κ : Type*} [DecidableEq ι] {c : κ → Finset ι}
    (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) (S : Finset κ) :
    indicator (S.biUnion c) = ∑ i ∈ S, indicator (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hd : Disjoint (c a) (S.biUnion c) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i hi => hc a i fun h => ha (h ▸ hi)
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih, indicator_add_of_disjoint hd]

/-- The product of two indicators is the indicator of the intersection. -/
theorem indicator_mul_indicator [DecidableEq ι] (s t : Finset ι) (i : ι) :
    indicator s i * indicator t i = indicator (s ∩ t) i := by
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

/-- The dot product of two indicators counts the intersection modulo two. -/
theorem indicator_dotProduct_indicator [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    indicator s ⬝ᵥ indicator t = ((s ∩ t).card : F2) := by
  simp only [dotProduct]
  simp_rw [indicator_mul_indicator]
  simp only [indicator_apply, Finset.sum_boole, Finset.filter_univ_mem]

/-- Two indicators are orthogonal exactly when the intersection is even. -/
theorem indicator_dotProduct_indicator_eq_zero_iff [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    indicator s ⬝ᵥ indicator t = 0 ↔ 2 ∣ (s ∩ t).card := by
  rw [indicator_dotProduct_indicator, ZMod.natCast_eq_zero_iff]

/-- A binary vector is determined by its support. -/
theorem support_injective [Fintype ι] : Function.Injective (support : (ι → F2) → Finset ι) := by
  intro c c' h
  funext i
  have hi : c i ≠ 0 ↔ c' i ≠ 0 := by rw [← mem_support, h, mem_support]
  rcases eq_zero_or_eq_one (c i) with h1 | h1 <;>
    rcases eq_zero_or_eq_one (c' i) with h2 | h2 <;> simp_all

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

/-- Restriction of a binary vector `f : ι → F2` to a finset `C : Finset ι`, zeroing coordinates
outside `C`. -/
def restrict [DecidableEq ι] (C : Finset ι) (f : ι → F2) : ι → F2 :=
  fun i => if i ∈ C then f i else 0

@[simp]
theorem restrict_apply [DecidableEq ι] (C : Finset ι) (f : ι → F2) (i : ι) :
    restrict C f i = if i ∈ C then f i else 0 :=
  rfl

/-- Setting a coordinate forgets a shift of that coordinate. -/
theorem update_add_single [DecidableEq ι] (u : ι → F2) (i : ι) (a b : F2) :
    Function.update (u + Pi.single i a) i b = Function.update u i b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- Two binary words agree outside the image of `g`. -/
def EqOffRange {α : Type*} (g : α → ι) (σ τ : ι → F2) : Prop := ∀ b, (∀ a, g a ≠ b) → σ b = τ b

instance {α : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (g : α → ι) (σ τ : ι → F2) :
    Decidable (EqOffRange g σ τ) := by
  unfold EqOffRange
  infer_instance

theorem eqOffRange_refl {α : Type*} {g : α → ι} (σ : ι → F2) : EqOffRange g σ σ :=
  fun _ _ => rfl

theorem eqOffRange_symm {α : Type*} {g : α → ι} {σ τ : ι → F2} (h : EqOffRange g σ τ) :
    EqOffRange g τ σ :=
  fun b hb => (h b hb).symm

theorem eqOffRange_trans {α : Type*} {g : α → ι} {σ ρ τ : ι → F2} (h : EqOffRange g σ ρ)
    (h' : EqOffRange g ρ τ) : EqOffRange g σ τ :=
  fun b hb => (h b hb).trans (h' b hb)

/-- The parity of a binary word: the sum of its bits. -/
def parity [Fintype ι] (s : ι → F2) : F2 := ∑ i, s i

theorem parity_add [Fintype ι] (s u : ι → F2) : parity (s + u) = parity s + parity u := by
  simp [parity, Finset.sum_add_distrib]

/-- The action of the `CNOT` with control `c` and target `t` on binary words. -/
def cnotMap [DecidableEq ι] (c t : ι) (s : ι → F2) : ι → F2 :=
  Function.update s t (s t + s c)

theorem cnotMap_eq [DecidableEq ι] (c t : ι) (s : ι → F2) :
    cnotMap c t s = s + Pi.single t (s c) := by
  funext q
  by_cases h : q = t
  · subst h; simp [cnotMap]
  · simp [cnotMap, h]

/-- The `CNOT` between two different positions is an involution. -/
theorem cnotMap_cnotMap [DecidableEq ι] {c t : ι} (h : c ≠ t) (s : ι → F2) :
    cnotMap c t (cnotMap c t s) = s := by
  funext q
  by_cases hq : q = t
  · subst hq
    simp only [cnotMap, Function.update_self, Function.update_of_ne h]
    rw [add_assoc, add_self, add_zero]
  · simp only [cnotMap, Function.update_of_ne hq]

theorem cnotMap_add [DecidableEq ι] (c t : ι) (s s' : ι → F2) :
    cnotMap c t (s + s') = cnotMap c t s + cnotMap c t s' := by
  rw [cnotMap_eq, cnotMap_eq, cnotMap_eq]
  funext q
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> abel

/-- Bit `i` of the natural number `x`, as an element of `F2`. -/
def ofNatBit (x i : ℕ) : F2 := if x.testBit i then 1 else 0

@[simp] theorem ofNatBit_zero (i : ℕ) : ofNatBit 0 i = 0 := by
  simp [ofNatBit]

/-- A bit of an exclusive or is the sum of the bits. -/
theorem ofNatBit_xor (x y i : ℕ) : ofNatBit (x ^^^ y) i = ofNatBit x i + ofNatBit y i := by
  simp only [ofNatBit, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- The bits of a power of two. -/
theorem ofNatBit_two_pow (k i : ℕ) : ofNatBit (2 ^ k) i = if k = i then 1 else 0 := by
  rw [ofNatBit, Nat.testBit_two_pow]
  by_cases h : k = i <;> simp [h]

end F2

/-- Overwriting a word on the image of an injective map by its own values there does nothing. -/
theorem _root_.Function.Injective.extend_comp_self {α β γ : Type*} {j : α → β}
    (hj : Function.Injective j) (y : β → γ) : Function.extend j (y ∘ j) y = y := by
  funext q
  by_cases h : ∃ a, j a = q
  · obtain ⟨a, rfl⟩ := h
    rw [hj.extend_apply, Function.comp_apply]
  · rw [Function.extend_apply' _ _ _ h]
