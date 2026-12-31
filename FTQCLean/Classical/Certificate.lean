/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Bitwise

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

/-- Soundness and completeness of the enumeration by support: the depth-first check succeeds
if and only if every word of weight at most `w`, nonzero unless `used` is set, leads to an
accepted state. With the syndrome as state this is the test of Gottesman, Proposition 4.5,
p. 64, on an explicit parity-check matrix. -/
theorem lowWeightCheck_eq_true_iff' [Zero A] [DecidableEq A] (step : S → A → C → S)
    (ok : S → Bool) {nz : List A} (hnz : ∀ a, a ∈ nz ↔ a ≠ 0) (cols : List C) (w : ℕ) (s : S)
    (used : Bool) :
    lowWeightCheck step ok nz cols w s used = true ↔
      ∀ x : Fin cols.length → A, (used = true ∨ x ≠ 0) → hammingNorm x ≤ w →
        ok (lowWeightState step cols s x) = true := by
  induction cols generalizing w s used with
  | nil =>
    have hx : ∀ x : Fin ([] : List C).length → A, x = 0 := fun x =>
      funext fun i => absurd i.isLt (Nat.not_lt_zero _)
    simp only [lowWeightCheck, lowWeightState]
    constructor
    · intro h x hu _
      rcases hu with hu | hu
      · simpa [hu] using h
      · exact absurd (hx x) hu
    · intro h
      cases used with
      | false => simp
      | true => simpa using h 0 (Or.inl rfl) (by simp)
  | cons c cs ih =>
    have key : ∀ x : Fin (cs.length + 1) → A, hammingNorm x =
        (if x 0 = 0 then 0 else 1) + hammingNorm fun i : Fin cs.length => x i.succ :=
      hammingNorm_fin_succ
    simp only [lowWeightCheck, Bool.and_eq_true, lowWeightState]
    constructor
    · rintro ⟨h0, h1⟩ x hu hw
      rw [key x] at hw
      by_cases hx0 : x 0 = 0
      · simp only [hx0, ↓reduceIte] at hw ⊢
        refine (ih w s used).1 h0 (fun i => x i.succ) ?_ (by simpa using hw)
        rcases hu with hu | hu
        · exact Or.inl hu
        · refine Or.inr fun h => hu ?_
          funext i
          exact Fin.cases hx0 (fun j => congrFun h j) i
      · simp only [hx0, ↓reduceIte] at hw ⊢
        cases w with
        | zero => omega
        | succ w =>
          simp only [List.all_eq_true] at h1
          exact (ih w _ true).1 (h1 (x 0) ((hnz _).2 hx0)) (fun i => x i.succ) (Or.inl rfl)
            (by omega)
    · intro h
      refine ⟨(ih w s used).2 fun y hu hw => ?_, ?_⟩
      · have h' := h (Fin.cons 0 y) ?_ ?_
        · simpa using h'
        · rcases hu with hu | hu
          · exact Or.inl hu
          · refine Or.inr fun h0 => hu ?_
            funext i
            simpa using congrFun h0 i.succ
        · rw [key]
          simpa using hw
      · cases w with
        | zero => rfl
        | succ w =>
          simp only [List.all_eq_true]
          intro a ha
          have ha0 : a ≠ 0 := (hnz a).1 ha
          refine (ih w _ true).2 fun y _ hw => ?_
          have h' := h (Fin.cons a y) (Or.inr fun h0 => ha0 (by simpa using congrFun h0 0)) ?_
          · simpa [ha0] using h'
          · have hk : hammingNorm (Fin.cons a y : Fin (cs.length + 1) → A) =
                1 + hammingNorm y := by
              rw [key]
              simp [ha0]
            have hle : hammingNorm (Fin.cons a y : Fin (cs.length + 1) → A) ≤ w + 1 := by
              rw [hk]
              omega
            exact hle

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

/-- A word of `r` binary digits, read as a number with the digit `v i` at the place `2 ^ i`,
is less than `2 ^ r`. -/
theorem bitmask_sum_lt_two_pow : ∀ {r : ℕ} (v : Fin r → ZMod 2),
    ∑ i : Fin r, (v i).val * 2 ^ (i : ℕ) < 2 ^ r
  | 0, _ => by simp
  | r + 1, v => by
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := bitmask_sum_lt_two_pow fun i : Fin r => v i.castSucc
    have h2 : (v (Fin.last r)).val * 2 ^ r ≤ 1 * 2 ^ r :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (ZMod.val_lt _))
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
    omega

/-- The binary digit at place `j` of the number with digits `v i` at the places `2 ^ i` is the
digit `v j`, and zero beyond the length. -/
theorem testBit_bitmask_sum : ∀ {r : ℕ} (v : Fin r → ZMod 2) (j : ℕ),
    (∑ i : Fin r, (v i).val * 2 ^ (i : ℕ)).testBit j =
      if h : j < r then decide (v ⟨j, h⟩ = 1) else false
  | 0, _, j => by simp
  | r + 1, v, j => by
    have h2 : (v (Fin.last r)).val < 2 := ZMod.val_lt _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _
      (bitmask_sum_lt_two_pow fun i : Fin r => v i.castSucc), testBit_bitmask_sum]
    rcases lt_trichotomy j r with hj | rfl | hj
    · simp [hj, Nat.lt_succ_of_lt hj]
    · have hl : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) = Fin.last j := rfl
      simp only [lt_irrefl, dite_false, Nat.sub_self, Nat.testBit_zero, Nat.lt_succ_self,
        dite_true, hl]
      generalize v (Fin.last j) = a at h2 ⊢
      revert a; decide
    · have hj' : ¬ j < r + 1 := by omega
      simp only [hj', dite_false, (lt_asymm hj)]
      have h4 : 2 ^ 1 ≤ 2 ^ (j - r) := Nat.pow_le_pow_right two_pos (by omega)
      exact Nat.testBit_eq_false_of_lt (h2.trans_le h4)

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
binary representations. The three laws say that this storage is faithful to the syndromes
of Gottesman, Definition 4.6, p. 64. -/
def bitmask (r : ℕ) : SyndromePacking (ZMod 2) (Fin r) ℕ where
  enc v := ∑ i : Fin r, (v i).val * 2 ^ (i : ℕ)
  add := Nat.xor
  smul a s := if a = 0 then 0 else s
  isZero s := s == 0
  isZero_enc v := by
    simp only [beq_iff_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, mul_eq_zero,
      pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, or_false, ZMod.val_eq_zero]
    exact ⟨funext, fun h i => congrFun h i⟩
  add_enc u v := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    change (_ ^^^ _ : ℕ).testBit j = _
    rw [Nat.testBit_xor, testBit_bitmask_sum, testBit_bitmask_sum, testBit_bitmask_sum]
    split_ifs
    · have key : ∀ a b : ZMod 2, (decide (a = 1) ^^ decide (b = 1)) = decide (a + b = 1) := by
        decide
      exact key _ _
    · rfl
  smul_enc a v := by
    by_cases ha : a = 0
    · simp [ha]
    · have ha1 : a = 1 := by
        generalize a = b at ha ⊢
        revert b
        decide
      simp [ha1]

end SyndromePacking

/-- The binary word of the bits of a mask: the `i`-th entry is the `i`-th bit of `m`. -/
def maskVec {n : ℕ} (m : ℕ) : Fin n → ZMod 2 := fun i => if m.testBit i then 1 else 0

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

/-- With syndromes as states, the state reached on a word is the stored form of the start
syndrome plus the syndrome of the word. -/
theorem lowWeightState_enc {S : Type*} (P : SyndromePacking K κ S) :
    ∀ (cols : List S) (v : Fin cols.length → κ → K), (∀ i, cols.get i = P.enc (v i)) →
      ∀ (u : κ → K) (x : Fin cols.length → K),
        lowWeightState (fun s a c => P.add s (P.smul a c)) cols (P.enc u) x =
          P.enc (u + ∑ i, x i • v i)
  | [], _, _, u, _ => by simp [lowWeightState]
  | c :: cs, v, hv, u, x => by
    have hc : c = P.enc (v 0) := hv 0
    have hstep : (if x 0 = 0 then P.enc u else P.add (P.enc u) (P.smul (x 0) c)) =
        P.enc (u + x 0 • v 0) := by
      split_ifs with h0
      · simp [h0]
      · rw [hc, P.smul_enc, P.add_enc]
    have ih := lowWeightState_enc P cs (fun i => v i.succ) (fun i => hv i.succ)
      (u + x 0 • v 0) (fun i => x i.succ)
    have hsum : ∑ i : Fin (cs.length + 1), x i • v i = x 0 • v 0 + ∑ i : Fin cs.length,
        x i.succ • v i.succ := Fin.sum_univ_succ _
    simp only [lowWeightState]
    rw [hstep, ih, add_assoc]
    exact congrArg (fun t => P.enc (u + t)) hsum.symm

/-- The distance certificate by enumeration of supports. Let `H` be a parity-check matrix
with `n` columns, `cols` the list of its columns in stored form and `nz` the list of the
nonzero scalars. If the depth-first check over the words of weight at most `d` finds no
nonzero word with zero syndrome, the code has distance at least `d + 1`
(Gottesman, Proposition 4.5, p. 64, in computable form). -/
theorem natCast_le_minDist_ofCheck_of_lowWeightCheck {S : Type*} {n : ℕ}
    (H : Matrix κ (Fin n) K) (P : SyndromePacking K κ S) {nz : List K}
    (hnz : ∀ a, a ∈ nz ↔ a ≠ 0) {cols : List S}
    (hcols : cols = List.ofFn fun j => P.enc (H.col j)) {d : ℕ}
    (h : lowWeightCheck (fun s a c => P.add s (P.smul a c)) (fun s => !P.isZero s) nz cols d
      (P.enc 0) false = true) :
    ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (ofCheck H : Set (Fin n → K)) := by
  subst hcols
  rw [natCast_le_minDist_ofCheck_iff]
  intro x hx0 hxd hx
  rw [lowWeightCheck_eq_true_iff _ _ hnz] at h
  let e : Fin (List.ofFn fun j => P.enc (H.col j)).length ≃ Fin n :=
    finCongr List.length_ofFn
  have hne : x ∘ e ≠ 0 := fun h0 => hx0 (funext fun j => by simpa using congrFun h0 (e.symm j))
  have h1 := h (x ∘ e) hne (by rw [hammingNorm_comp_equiv]; omega)
  rw [lowWeightState_enc P _ (fun i => H.col (e i)) (fun i => by simp [e]; rfl)] at h1
  have hsum : ∑ i, (x ∘ e) i • H.col (e i) = H *ᵥ x := by
    refine (Equiv.sum_comp e fun j => x j • H.col j).trans ?_
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hsum, zero_add, hx] at h1
  simp [(P.isZero_enc 0).2 rfl] at h1

end Distance

end LinearCode
