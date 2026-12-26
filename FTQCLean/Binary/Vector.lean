/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Data.Matrix.Mul
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.LinearCombination

/-!
# Binary vectors: restrictions, signs and weights

A binary vector is a function `ι → F2`. This file collects the identities on binary vectors which
are used throughout the library: changing one coordinate, restricting to a set of coordinates,
splitting a sum over the vectors of a composite register, and the elementary laws of the Hamming
weight.

Source: Gottesman, Section 3.4.3 (binary vectors).

## Main definitions

* `F2.restrict`: the restriction of a binary vector to a set of coordinates.
* `F2.AgreeOffRange`: two binary vectors agree outside the range of a map.

## Main statements

* `F2.vec_add_single`: adding `a` to the coordinate `q` is an update of this coordinate.
* `F2.neg_one_pow_val_sum`: the sign of a sum is the product of the signs.
* `F2.sum_sum_elim`: a sum over the vectors of a composite register is a double sum.
* `F2.sum_neg_one_pow_dotProduct`: the character sum over all binary vectors.
* `F2.hammingNorm_sum_elim`, `F2.hammingNorm_add_add_two_mul`,
  `F2.dotProduct_eq_hammingNorm`: the Hamming weight of a joint vector, of a sum, and its parity.
-/

open Finset

namespace F2

variable {ι κ : Type*}

/-! ### Coordinates -/

/-- Restriction of a binary vector `f : ι → F2` to a finset `C : Finset ι`, zeroing coordinates
outside `C`. -/
def restrict [DecidableEq ι] (C : Finset ι) (f : ι → F2) : ι → F2 :=
  fun i => if i ∈ C then f i else 0

/-- Two binary vectors agree outside the range of `g`. -/
def AgreeOffRange (g : κ → ι) (σ τ : ι → F2) : Prop := ∀ i, (∀ k, g k ≠ i) → σ i = τ i

/-- Adding `a` to the coordinate `q` is an update of this coordinate. -/
theorem vec_add_single [DecidableEq ι] (x : ι → F2) (q : ι) (a : F2) :
    x + Pi.single q a = Function.update x q (x q + a) := by
  funext i
  by_cases h : i = q
  · subst h; simp
  · simp [h]

/-- An update of the coordinate `q` forgets a preceding addition to it. -/
theorem update_vec_add_single [DecidableEq ι] (x : ι → F2) (q : ι) (a e : F2) :
    Function.update (x + Pi.single q a) q e = Function.update x q e := by
  rw [vec_add_single, Function.update_idem]

/-! ### Sums over binary vectors -/

/-- The sign `(-1) ^ (∑ f j)` of a sum of bits is the product of the signs. -/
theorem neg_one_pow_val_sum {R : Type*} [CommMonoid R] [HasDistribNeg R] (s : Finset ι)
    (f : ι → F2) : (-1 : R) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : R) ^ (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, neg_one_pow_val_add, ih]

/-- A sum over the vectors of the register `ι ⊕ κ` as a double sum over its two parts. -/
theorem sum_sum_elim [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {M : Type*}
    [AddCommMonoid M] (f : (ι ⊕ κ → F2) → M) :
    ∑ u, f u = ∑ y : ι → F2, ∑ v : κ → F2, f (Sum.elim y v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ F2) _ _ fun u ↦ by
    simp [Equiv.sumArrowEquivProdArrow]

/-- A sum over the vectors agreeing with `τ` outside the coordinate `q` is a sum over the value of
this coordinate. -/
theorem sum_agree_off_one [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] (q : ι)
    (τ : ι → F2) (f : (ι → F2) → M) :
    ∑ σ, (if ∀ w, w ≠ q → σ w = τ w then f σ else 0) = ∑ x, f (Function.update τ q x) := by
  rw [← Finset.sum_filter]
  have hu : ∀ σ ∈ univ.filter fun σ : ι → F2 => ∀ w, w ≠ q → σ w = τ w,
      Function.update τ q (σ q) = σ := fun σ hσ =>
    (Function.eq_update_iff.2 ⟨rfl, (mem_filter.1 hσ).2⟩).symm
  refine Finset.sum_nbij' (fun σ => σ q) (Function.update τ q) (by simp) (fun x _ => ?_) hu
    (fun x _ => Function.update_self ..) fun σ hσ => by rw [hu σ hσ]
  simp only [mem_filter, mem_univ, true_and]
  exact fun w hw => Function.update_of_ne hw _ _

/-- The character sum `∑_b (-1)^{b · v} = 2^n [v = 0]`. -/
theorem sum_neg_one_pow_dotProduct {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    [Fintype ι] [DecidableEq ι] (v : ι → F2) :
    ∑ b : ι → F2, (-1 : R) ^ (b ⬝ᵥ v).val = if v = 0 then (2 : R) ^ Fintype.card ι else 0 := by
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 : (Pi.single i (1 : F2)) ⬝ᵥ v = 1 := by
      rw [single_dotProduct, one_mul]
      exact F2.eq_one_of_ne_zero hi
    set T := ∑ b : ι → F2, (-1 : R) ^ (b ⬝ᵥ v).val
    have hT : T = -T := by
      calc T = ∑ b : ι → F2, (-1 : R) ^ ((b + Pi.single i 1) ⬝ᵥ v).val :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [add_dotProduct, neg_one_pow_val_add, h1, ZMod.val_one, pow_one,
            mul_neg_one, sum_neg_distrib, T]
    have h2 : 2 * T = 0 := by linear_combination hT
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### The Hamming weight -/

/-- A binary vector vanishing outside `U` has weight at most `#U`. -/
theorem hammingNorm_le_card_of_forall [Fintype ι] {w : ι → F2} (U : Finset ι)
    (h : ∀ i ∉ U, w i = 0) : hammingNorm w ≤ U.card := by
  refine Finset.card_le_card fun i hi => ?_
  by_contra hU
  exact (Finset.mem_filter.1 hi).2 (h i hU)

/-- The weight of a joint vector is the sum of the weights of its parts. -/
theorem hammingNorm_sum_elim [Fintype ι] [Fintype κ] (f : ι → F2) (g : κ → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The addition law of the weight: `|x + y| + 2 |x * y| = |x| + |y|`. -/
theorem hammingNorm_add_add_two_mul [Fintype ι] (x y : ι → F2) :
    hammingNorm (x + y) + 2 * hammingNorm (fun i => x i * y i) =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i * y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

/-- The dot product of `u` and `v` is the parity of the weight of `u · v`. -/
theorem dotProduct_eq_hammingNorm [Fintype ι] (u v : ι → F2) :
    u ⬝ᵥ v = (hammingNorm (fun q => u q * v q) : F2) := by
  classical
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases F2.eq_zero_or_eq_one (u q * v q) with h | h <;> simp [h]

end F2
