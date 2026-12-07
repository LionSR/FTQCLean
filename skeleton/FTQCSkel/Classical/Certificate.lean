/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Linear
import Mathlib.Algebra.Field.ZMod

/-!
# Certificates for explicit codes

An explicit code is a literal matrix. Its parameters are obtained from facts that the kernel
checks by evaluation (`decide`), through the soundness theorems of this file.

* **Dimension.** The rank of a matrix is not decidable by evaluation. A right inverse `B` with
  `H * B = 1` is checked by one matrix product and gives the dimension of `ofCheck H` and of
  `ofGenerator H`.
* **Distance, from below.** For a code given by a parity-check matrix, no nonzero word of
  weight less than `d` has zero syndrome. For small lengths the statement over all words is
  checked directly (`LinearCode.natCast_le_minDist_ofCheck_iff`). In general the words of
  weight at most `w` are enumerated by their supports, depth first along the coordinates, with
  the syndrome accumulated column by column: this is `lowWeightCheck`, a `Bool`-valued program
  that never builds a word. Its cost is the number `∑ j ≤ w, (q - 1) ^ j * n.choose j` of words
  visited, one addition of syndromes each. For a code given by a generator matrix with few
  rows, all codewords are enumerated instead (`LinearCode.natCast_le_minDist_ofGenerator`).
* **Distance, from above.** One codeword of weight `d` (`LinearCode.minDist_le_hammingNorm`).

The state accumulated by `lowWeightCheck` is an arbitrary type: syndromes may be functions,
lists, or bit masks stored in natural numbers. A `SyndromePacking` says how syndromes are
stored; the packing by functions needs no proof, and the packing of binary syndromes in
natural numbers with bitwise exclusive or is the fast one.

Source: this file serves the explicit codes of Gottesman, Chapters 3 to 5, 8 and 11.

## Main definitions

* `lowWeightCheck step ok nz cols w s used`: the depth-first check.
* `lowWeightState step cols s x`: the state reached along the word `x`.
* `SyndromePacking K κ S`, `SyndromePacking.function`, `SyndromePacking.bitmask`.

## Main statements

* `lowWeightCheck_eq_true_iff`: the check succeeds if and only if every nonzero word of weight
  at most `w` leads to an accepted state.
* `LinearCode.finrank_ofCheck_add_card_of_mul_eq_one`,
  `LinearCode.finrank_ofGenerator_of_mul_eq_one`,
  `LinearCode.ofGenerator_eq_ofCheck_of_mul_eq_one`: dimension certificates.
* `LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck`: the distance certificate.
-/

open Finset Function Module Matrix

/-! ### Enumeration of low-weight words by support -/

section LowWeight

variable {S A C : Type*}

/-- Depth-first check over all words of weight at most `w` on the coordinates listed by
`cols`. The state `s` is updated by `step s a c` when the coordinate with data `c` carries the
nonzero letter `a`, and is unchanged at a coordinate carrying zero; `nz` lists the nonzero
letters. At the end of the coordinates the state must satisfy `ok`, unless no nonzero letter
was used (`used = false`). -/
def lowWeightCheck (step : S → A → C → S) (ok : S → Bool) (nz : List A) :
    List C → ℕ → S → Bool → Bool
  | [], _, s, used => !used || ok s
  | c :: cs, w, s, used =>
    lowWeightCheck step ok nz cs w s used &&
      (match w with
       | 0 => true
       | w + 1 => nz.all fun a => lowWeightCheck step ok nz cs w (step s a c) true)

/-- The state reached by `lowWeightCheck` along the word `x`. -/
def lowWeightState [Zero A] [DecidableEq A] (step : S → A → C → S) :
    (cols : List C) → S → (Fin cols.length → A) → S
  | [], s, _ => s
  | c :: cs, s, x =>
    lowWeightState step cs (if x 0 = 0 then s else step s (x 0) c) fun i => x i.succ

-- SKEL unit=classical.certificate size=M route=induction on cols, splitting a word as Fin.cons
/-- Soundness and completeness of the enumeration by support: the depth-first check succeeds
if and only if every word of weight at most `w`, nonzero unless `used` is set, leads to an
accepted state. -/
theorem lowWeightCheck_eq_true_iff' [Zero A] [DecidableEq A] (step : S → A → C → S)
    (ok : S → Bool) {nz : List A} (hnz : ∀ a, a ∈ nz ↔ a ≠ 0) (cols : List C) (w : ℕ) (s : S)
    (used : Bool) :
    lowWeightCheck step ok nz cols w s used = true ↔
      ∀ x : Fin cols.length → A, (used = true ∨ x ≠ 0) → hammingNorm x ≤ w →
        ok (lowWeightState step cols s x) = true := by
  sorry

/-- The enumeration by support, started with no letter used: the check succeeds if and only
if every nonzero word of weight at most `w` leads to an accepted state. -/
theorem lowWeightCheck_eq_true_iff [Zero A] [DecidableEq A] (step : S → A → C → S)
    (ok : S → Bool) {nz : List A} (hnz : ∀ a, a ∈ nz ↔ a ≠ 0) (cols : List C) (w : ℕ) (s : S) :
    lowWeightCheck step ok nz cols w s false = true ↔
      ∀ x : Fin cols.length → A, x ≠ 0 → hammingNorm x ≤ w →
        ok (lowWeightState step cols s x) = true := by
  simpa using lowWeightCheck_eq_true_iff' step ok hnz cols w s false

end LowWeight

/-! ### Storage of syndromes -/

/-- A way to store the syndromes `κ → K` of a code in a type `S` on which sums, scalar
multiples and the test for zero are computed. -/
structure SyndromePacking (K κ S : Type*) [Field K] where
  /-- The stored form of a syndrome. -/
  enc : (κ → K) → S
  /-- Addition of stored syndromes. -/
  add : S → S → S
  /-- Multiplication of a stored syndrome by a scalar. -/
  smul : K → S → S
  /-- The test for the zero syndrome. -/
  isZero : S → Bool
  /-- Only the zero syndrome is stored as a value that tests as zero. -/
  isZero_enc : ∀ v, isZero (enc v) = true ↔ v = 0
  /-- Stored addition is addition. -/
  add_enc : ∀ u v, add (enc u) (enc v) = enc (u + v)
  /-- Stored scalar multiplication is scalar multiplication. -/
  smul_enc : ∀ (a : K) (v), smul a (enc v) = enc (a • v)

namespace SyndromePacking

/-- Syndromes stored as functions, with no packing. Evaluation is slow; this packing is for
short codes. -/
def function (K κ : Type*) [Field K] [DecidableEq K] [Fintype κ] :
    SyndromePacking K κ (κ → K) where
  enc v := v
  add u v := u + v
  smul a v := a • v
  isZero v := decide (v = 0)
  isZero_enc v := by simp
  add_enc _ _ := rfl
  smul_enc _ _ := rfl

/-- Binary syndromes of length `r` stored as the natural number with binary digits the
entries of the syndrome; addition is bitwise exclusive or, which the kernel computes on
binary representations. -/
def bitmask (r : ℕ) : SyndromePacking (ZMod 2) (Fin r) ℕ where
  enc v := ∑ i : Fin r, (v i).val * 2 ^ (i : ℕ)
  add := Nat.xor
  smul a s := if a = 0 then 0 else s
  isZero s := s == 0
  -- SKEL unit=classical.certificate size=S route=a sum of distinct powers of two is not zero
  isZero_enc := by
    sorry
  -- SKEL unit=classical.certificate size=M route=Nat.eq_of_testBit_eq, testBit of the digit sum
  add_enc := by
    sorry
  -- SKEL unit=classical.certificate size=S route=cases a = 0 or a = 1 in ZMod 2
  smul_enc := by
    sorry

end SyndromePacking

namespace LinearCode

variable {K ι κ : Type*} [Field K]

/-! ### Dimension certificates -/

section Dimension

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A parity-check matrix `H` with `r` rows and a right inverse checks a code of dimension
`n - r`. -/
theorem finrank_ofCheck_add_card_of_mul_eq_one {H : Matrix κ ι K} {B : Matrix ι κ K}
    (h : H * B = 1) : finrank K (ofCheck H) + Fintype.card κ = Fintype.card ι :=
  Matrix.finrank_ker_mulVecLin_add_card_of_mul_eq_one h

/-- A generator matrix `G` with `k` rows and a right inverse generates a code of dimension
`k`. -/
theorem finrank_ofGenerator_of_mul_eq_one {G : Matrix κ ι K} {B : Matrix ι κ K}
    (h : G * B = 1) : finrank K (ofGenerator G) = Fintype.card κ :=
  Matrix.finrank_span_row_of_mul_eq_one h

/-- The code generated by `G` is the code checked by `H` as soon as `H * Gᵀ = 0`, both
matrices have right inverses, and the numbers of rows add up to the length. -/
theorem ofGenerator_eq_ofCheck_of_mul_eq_one {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {G : Matrix κ' ι K} {H : Matrix κ ι K} {B : Matrix ι κ K} {B' : Matrix ι κ' K}
    (hGH : H * G.transpose = 0) (hH : H * B = 1) (hG : G * B' = 1)
    (hcard : Fintype.card κ' + Fintype.card κ = Fintype.card ι) :
    ofGenerator G = ofCheck H := by
  refine ofGenerator_eq_ofCheck hGH ?_
  rw [Matrix.rank_eq_card_of_mul_eq_one hH, Matrix.rank_eq_card_of_mul_eq_one hG, hcard]

end Dimension

/-! ### Distance certificates -/

section Distance

variable [DecidableEq K]

-- SKEL unit=classical.certificate size=M route=lowWeightCheck_eq_true_iff; state is enc (H *ᵥ x)
/-- The distance certificate by enumeration of supports. Let `H` be a parity-check matrix
with `n` columns, `cols` the list of its columns in stored form and `nz` the list of the
nonzero scalars. If the depth-first check over the words of weight at most `d` finds no
nonzero word with zero syndrome, the code has distance at least `d + 1`. -/
theorem natCast_le_minDist_ofCheck_of_lowWeightCheck {S : Type*} {n : ℕ}
    (H : Matrix κ (Fin n) K) (P : SyndromePacking K κ S) {nz : List K}
    (hnz : ∀ a, a ∈ nz ↔ a ≠ 0) {cols : List S}
    (hcols : cols = List.ofFn fun j => P.enc (H.col j)) {d : ℕ}
    (h : lowWeightCheck (fun s a c => P.add s (P.smul a c)) (fun s => !P.isZero s) nz cols d
      (P.enc 0) false = true) :
    ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (ofCheck H : Set (Fin n → K)) := by
  sorry

end Distance

end LinearCode
