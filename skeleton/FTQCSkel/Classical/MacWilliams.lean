/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Dual
import FTQCSkel.ForMathlib.Combinatorics.Krawtchouk
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Weight distributions and the MacWilliams identity

The weight distribution of a code counts its words of each weight. The MacWilliams identity
expresses the weight distribution of the dual of an additive code through the weight
distribution of the code and the Krawtchouk polynomials.

The identity is stated first for an additive code over a finite abelian group `A` and a
duality given by a pairing `f : A → A → R` that is multiplicative in its first argument and
whose rows at nonzero letters sum to zero. This one statement gives the identity for linear
codes over a finite field (the pairing is an additive character applied to the product) and
for the stabilizer and the normalizer of a stabilizer code (the letters are the one-qubit
Pauli operators up to phase and the pairing is the commutation sign), which is the quantum
MacWilliams identity restricted to stabilizer codes.

The book has no classical MacWilliams identity; these statements are the classical
counterpart of its Theorem 7.8.

Source: Gottesman, Section 7.4.2 (Theorem 7.8, p. 118, for the quantum identity).

## Main definitions

* `ClassicalCode.weightCount C j`: the number of words of `C` of weight `j`.
* `ClassicalCode.pairingDual f C`: the words `y` with `∏ k, f (x k) (y k) = 1` for all `x ∈ C`.

## Main statements

* `ClassicalCode.macWilliams_pairing`: the MacWilliams identity for additive codes.
* `LinearCode.macWilliams`: the MacWilliams identity for linear codes over a finite field.
-/

open Finset Function Module

namespace ClassicalCode

variable {A ι R : Type*}

/-- The number of words of weight `j` in the code `C`: the coefficient `A_j` of its weight
enumerator. -/
noncomputable def weightCount [Fintype ι] [Zero A] [DecidableEq A] (C : Set (ι → A)) (j : ℕ) :
    ℕ :=
  {x | x ∈ C ∧ hammingNorm x = j}.ncard

/-- The dual of a code with respect to a pairing `f` of letters with values in a commutative
ring: the words `y` such that the product over the coordinates of `f (x k) (y k)` is `1` for
every codeword `x`. -/
def pairingDual [Fintype ι] [CommMonoid R] (f : A → A → R) (C : Set (ι → A)) : Set (ι → A) :=
  {y | ∀ x ∈ C, ∏ k, f (x k) (y k) = 1}

theorem mem_pairingDual [Fintype ι] [CommMonoid R] {f : A → A → R} {C : Set (ι → A)}
    {y : ι → A} : y ∈ pairingDual f C ↔ ∀ x ∈ C, ∏ k, f (x k) (y k) = 1 :=
  Iff.rfl

variable [Fintype ι] [DecidableEq A]

/-- Over a finite alphabet, the number of words of weight `j` of `C` is the size of the finite
set of all words of `C` of weight `j`. -/
theorem weightCount_eq_card_filter [DecidableEq ι] [Zero A] [Fintype A] (C : Set (ι → A))
    [DecidablePred (· ∈ C)] (j : ℕ) :
    weightCount C j = #{x | x ∈ C ∧ hammingNorm x = j} := by
  rw [weightCount, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Over a finite alphabet, a code has no word of weight `j` exactly when its weight count at
`j` vanishes. -/
theorem weightCount_eq_zero_iff [Zero A] [Finite A] {C : Set (ι → A)} {j : ℕ} :
    weightCount C j = 0 ↔ ∀ x ∈ C, hammingNorm x ≠ j := by
  rw [weightCount, Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

/-- There are no words of weight greater than the length (the classical counterpart of
the weight enumerator of Gottesman, Definition 7.1, p. 115). -/
theorem weightCount_eq_zero_of_card_lt [Zero A] (C : Set (ι → A)) {j : ℕ}
    (hj : Fintype.card ι < j) : weightCount C j = 0 := by
  rw [weightCount, ← Set.ncard_empty (ι → A)]
  congr 1
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨-, hx⟩
  exact (hj.trans_le (hx ▸ hammingNorm_le_card_fintype)).false

/-- The weight distribution sums to the number of codewords (the classical counterpart
of the weight enumerator of Gottesman, Definition 7.1, p. 115). -/
theorem sum_weightCount [Zero A] [Finite A] (C : Set (ι → A)) :
    ∑ j ∈ range (Fintype.card ι + 1), weightCount C j = C.ncard := by
  classical
  have := Fintype.ofFinite A
  have hC : C.ncard = #{x | x ∈ C} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hC, card_eq_sum_card_fiberwise (f := hammingNorm) (t := range (Fintype.card ι + 1))
    fun x _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)]
  refine sum_congr rfl fun j _ => ?_
  rw [weightCount_eq_card_filter, filter_filter]

/-- An additive code has distance at least `d` if and only if it has no words of weight
strictly between `0` and `d` (the classical counterpart of Gottesman, Theorem 7.7,
p. 116). -/
theorem natCast_le_minDist_iff_weightCount [AddGroup A] [Finite A] (C : AddSubgroup (ι → A))
    {d : ℕ} :
    (d : ℕ∞) ≤ minDist (C : Set (ι → A)) ↔
      ∀ j, 0 < j → j < d → weightCount (C : Set (ι → A)) j = 0 := by
  simp only [natCast_le_minDist_addSubgroup_iff, weightCount_eq_zero_iff]
  constructor
  · rintro h j hj0 hjd x hx rfl
    exact absurd (h x hx (hammingNorm_pos_iff.1 hj0)) (by omega)
  · intro h x hx hx0
    by_contra hlt
    exact h _ (hammingNorm_pos_iff.2 hx0) (by omega) x hx rfl

-- SKEL unit=classical.macwilliams size=M route=character sums over C, sum_prod_eq_krawtchouk
/-- The MacWilliams identity for additive codes. Let `A` be a finite abelian group with `q`
elements and `f` a pairing of letters with values in an integral domain such that
`f (a + a') b = f a b * f a' b`, `f 0 b = 1`, `f a 0 = 1` and `∑ b, f a b = 0` for `a ≠ 0`.
Then for an additive code `C` of length `n` and every `j`,
`|C| * B_j = ∑ i ≤ n, A_i * K_j(i)`, where `A_i` and `B_j` count the words of weight `i` of
`C` and of weight `j` of its dual, and `K_j` is the Krawtchouk polynomial for `q` letters
(for stabilizer codes this is Gottesman, Theorem 7.8, p. 118, with `q = 4`). -/
theorem macWilliams_pairing [AddCommGroup A] [Fintype A] [CommRing R] [IsDomain R]
    (f : A → A → R) (hmul : ∀ a a' b, f (a + a') b = f a b * f a' b)
    (hf0 : ∀ b, f 0 b = 1) (hf0' : ∀ a, f a 0 = 1) (hf : ∀ a, a ≠ 0 → ∑ b, f a b = 0)
    (C : AddSubgroup (ι → A)) (j : ℕ) :
    (Nat.card C : R) * (weightCount (pairingDual f (C : Set (ι → A))) j : R) =
      ∑ i ∈ range (Fintype.card ι + 1), (weightCount (C : Set (ι → A)) i : R) *
        (krawtchouk (Fintype.card A - 1) (Fintype.card ι) j i : R) := by
  sorry

end ClassicalCode

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

-- SKEL unit=classical.macwilliams size=M route=macWilliams_pairing with a primitive character
/-- The MacWilliams identity for a linear code `C` of length `n` over a field with `q`
elements: `|C| * B_j = ∑ i ≤ n, A_i * K_j(i)`, where `A_i` and `B_j` count the words of weight
`i` of `C` and of weight `j` of its dual, and `K_j` is the Krawtchouk polynomial for `q`
letters (the classical counterpart of Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams (C : LinearCode K ι) (j : ℕ) :
    (Nat.card C : ℤ) * (ClassicalCode.weightCount (C.dual : Set (ι → K)) j : ℤ) =
      ∑ i ∈ range (Fintype.card ι + 1), (ClassicalCode.weightCount (C : Set (ι → K)) i : ℤ) *
        krawtchouk (Fintype.card K - 1) (Fintype.card ι) j i := by
  sorry

end LinearCode
