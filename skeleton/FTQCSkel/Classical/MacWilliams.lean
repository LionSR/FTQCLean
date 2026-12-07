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

/-- The character of an additive code `C` attached to a word `y` through a pairing `f` that is
multiplicative in its first argument: `x ↦ ∏ k, f (x k) (y k)`. -/
def pairingChar [AddCommGroup A] [CommMonoid R] (f : A → A → R)
    (hmul : ∀ a a' b, f (a + a') b = f a b * f a' b) (hf0 : ∀ b, f 0 b = 1)
    (C : AddSubgroup (ι → A)) (y : ι → A) : AddChar C R where
  toFun x := ∏ k, f ((x : ι → A) k) (y k)
  map_zero_eq_one' := by simp [hf0]
  map_add_eq_mul' x x' := by simp [hmul, prod_mul_distrib]

omit [DecidableEq A] in
/-- The character sum of an additive code: summing `∏ k, f (x k) (y k)` over the codewords `x`
gives the number of codewords when `y` is in the dual and zero otherwise. -/
theorem sum_pairingChar [AddCommGroup A] [CommRing R] [IsDomain R]
    (f : A → A → R) (hmul : ∀ a a' b, f (a + a') b = f a b * f a' b) (hf0 : ∀ b, f 0 b = 1)
    (C : AddSubgroup (ι → A)) [Fintype C] (y : ι → A) [Decidable (y ∈ pairingDual f C)] :
    ∑ x : C, pairingChar f hmul hf0 C y x =
      if y ∈ pairingDual f (C : Set (ι → A)) then (Fintype.card C : R) else 0 := by
  split_ifs with hy
  · refine AddChar.sum_eq_card_of_eq_one ?_
    ext x
    simpa [pairingChar] using hy x x.2
  · refine AddChar.sum_eq_zero_of_ne_one fun h => hy fun x hx => ?_
    exact congrArg (fun ψ : AddChar C R => ψ ⟨x, hx⟩) h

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
  classical
  have hsum := Finset.sum_comm (s := (univ : Finset C)) (t := {y : ι → A | hammingNorm y = j})
    (f := fun x y => pairingChar f hmul hf0 C y x)
  simp only [sum_pairingChar, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at hsum
  simp only [pairingChar, AddChar.coe_mk, sum_prod_eq_krawtchouk f hf0 hf0' hf] at hsum
  rw [Nat.card_eq_fintype_card, weightCount_eq_card_filter, mul_comm]
  rw [filter_filter] at hsum
  simp_rw [and_comm (b := _ ∈ pairingDual f _)] at hsum
  rw [← hsum, ← sum_subtype {x | x ∈ C} (by simp) fun x =>
      (krawtchouk (Fintype.card A - 1) (Fintype.card ι) j (hammingNorm x) : R),
    ← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (Fintype.card ι + 1))
      fun x _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul,
    weightCount_eq_card_filter, filter_filter]
  simp only [SetLike.mem_coe]

end ClassicalCode

/-- An additive character turns a finite sum into the product of its values. -/
theorem AddChar.map_sum_eq_prod {A M κ : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset κ) (g : κ → A) : ψ (∑ k ∈ s, g k) = ∏ k ∈ s, ψ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

omit [Fintype K] [DecidableEq K] in
/-- For a primitive additive character `ψ` of `K`, the dual of a linear code is its dual with
respect to the pairing `(a, b) ↦ ψ (a * b)`. -/
theorem pairingDual_eq_dual {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (C : LinearCode K ι) :
    ClassicalCode.pairingDual (fun a b => ψ (a * b)) (C : Set (ι → K)) = C.dual := by
  ext y
  have hprod : ∀ x : ι → K, ∏ k, ψ (x k * y k) = ψ (x ⬝ᵥ y) := fun x => by
    rw [dotProduct, AddChar.map_sum_eq_prod]
  simp only [ClassicalCode.mem_pairingDual, hprod, SetLike.mem_coe, mem_dual]
  refine ⟨fun h x hx => ?_, fun h x hx => by rw [h x hx, AddChar.map_zero_eq_one]⟩
  by_contra ht
  refine hψ ht (AddChar.ext _ _ fun c => ?_)
  rw [AddChar.mulShift_apply, AddChar.one_apply, mul_comm, ← smul_eq_mul, ← smul_dotProduct]
  exact h _ (C.smul_mem c hx)

/-- The MacWilliams identity for a linear code `C` of length `n` over a field with `q`
elements: `|C| * B_j = ∑ i ≤ n, A_i * K_j(i)`, where `A_i` and `B_j` count the words of weight
`i` of `C` and of weight `j` of its dual, and `K_j` is the Krawtchouk polynomial for `q`
letters (the classical counterpart of Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams (C : LinearCode K ι) (j : ℕ) :
    (Nat.card C : ℤ) * (ClassicalCode.weightCount (C.dual : Set (ι → K)) j : ℤ) =
      ∑ i ∈ range (Fintype.card ι + 1), (ClassicalCode.weightCount (C : Set (ι → K)) i : ℤ) *
        krawtchouk (Fintype.card K - 1) (Fintype.card ι) j i := by
  set ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  have h := ClassicalCode.macWilliams_pairing (fun a b => ψ (a * b))
    (fun a a' b => by rw [add_mul, AddChar.map_add_eq_mul]) (fun b => by simp)
    (fun a => by simp) (fun a ha => by simp_rw [mul_comm a]; simp [AddChar.sum_mulShift a hψ, ha])
    C.toAddSubgroup j
  rw [Submodule.coe_toAddSubgroup, pairingDual_eq_dual hψ] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  exact h

end LinearCode
