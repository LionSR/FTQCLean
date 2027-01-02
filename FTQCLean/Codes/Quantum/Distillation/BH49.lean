/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.BravyiHaahOutputErrors
import FTQCLean.Codes.Quantum.Transversal.Triorthogonal

/-!
# The 49-qubit triorthogonal code of Bravyi and Haah

Bravyi and Haah's Appendix "49-to-1 protocol" prints a `13 × 49` matrix `G₀` whose row space is
triply even (every weight is divisible by `8`); adding the all-ones row gives a triorthogonal
matrix `G` with one logical row, and hence a `[[49, 1, 5]]` code on which the transversal `T`
gate is the logical `T` gate with no Clifford correction.

This file transcribes the printed matrix and checks the claims that are finite computations on
it by `decide +kernel`:

* the 14 rows of `G` are triorthogonal (`bh49Row_isTriorthogonal`) and linearly independent
  (a right inverse is exhibited), so they form a `TriorthogonalMatrix` (`bh49`);
* the rows of `G₀` have weights `≡ 0 (mod 8)` and pairwise overlaps `≡ 0 (mod 4)`, so the row
  space of `G₀` is triply even (`bh49_eight_dvd_C_X`) and the transversal `T` gate is the exact
  logical `T` gate (`bh49_transversalT_logical`): the Clifford operator `U` of Bravyi–Haah's
  Lemma 2 is the identity;
* the code encodes one qubit (`bh49_numLogical`) and its `Z`-distance is exactly `5`
  (`bh49_zDistGE_five`, `bh49_exists_logical_weight_five`): no one or three columns of `G₀` sum
  to zero, and the columns `0, 1, 2, 15, 16` do.

The weight enumerator `W_49(x) = 1 + 32x⁸ + 442x¹⁶ + 6696x²⁴ + 1021x³²` and the leading
coefficient `1411` of the output error `q_49(p) = 1411p⁵ + ⋯` are in
`FTQCLean/Codes/Quantum/Distillation/BH49Enumerator.lean`.

Source: S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329,
arXiv:1209.2426v1, Appendix "49-to-1 protocol" (`app49`).

## Main definitions

* `BH49.bh49Row`: the rows of `G₀` (rows `0`–`12`) and the all-ones row (row `13`).
* `BH49.bh49`: the triorthogonal matrix, with one logical row and 13 stabilizer rows.
-/

open Matrix Finset

namespace BH49

/-- The printed rows of `G₀` (Bravyi–Haah, arXiv:1209.2426v1, Appendix `app49`) as binary
literals, column `0` being the most significant of the 49 digits; row `13` is the all-ones row
that is added to make `G`. -/
def bh49Code : Fin 14 → ℕ :=
  ![0b1111111111111110101010101010101010101010101010101,
    0b0000000000000000000111100110011000011001100110011,
    0b0000000000000001100000011001100110000000000000000,
    0b0000000000000000000000000000000001111000000001111,
    0b0000000000000000011110000000000000000111100000000,
    0b0000000000000000000001111000011110000000000000000,
    0b0000000000000000000000000111111110000000000000000,
    0b0000000000000000000000000000000001111111100000000,
    0b0000000000000000000000000000000000000000011111111,
    0b1010101010101010000000000000000000000000000000000,
    0b0110011001100110000000000000000000000000000000000,
    0b0001111000011110000000000000000000000000000000000,
    0b0000000111111110000000000000000000000000000000000,
    0b1111111111111111111111111111111111111111111111111]

/-- The rows of `G`: rows `0`–`12` are `G₀`, row `13` is the all-ones row. -/
def bh49Row (r : Fin 14) (j : Fin 49) : F2 :=
  if Nat.testBit (bh49Code r) (48 - j.val) then 1 else 0

/-- **The printed matrix is triorthogonal** (Bravyi–Haah, Definition 1): every pair and every
triple of distinct rows of `G` overlaps evenly. -/
theorem bh49Row_isTriorthogonal : Triorthogonal.IsTriorthogonal bh49Row := by
  refine ⟨by decide +kernel, fun a => ?_⟩
  fin_cases a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The logical row `G₁`: the all-ones row. -/
def bh49G₁ : Matrix (Fin 1) (Fin 49) F2 := Matrix.of fun _ ↦ bh49Row 13

/-- The stabilizer rows `G₀`. -/
def bh49G₀ : Matrix (Fin 13) (Fin 49) F2 := Matrix.of fun r ↦ bh49Row r.castSucc

/-- The stacked matrix `G`, indexed by `Fin 1 ⊕ Fin 13`. -/
def bh49Full : Matrix (Fin 1 ⊕ Fin 13) (Fin 49) F2 := Matrix.of (Sum.elim bh49G₁.row bh49G₀.row)

/-- The right inverse of `G`: row `j` lists, in the order `G₀` rows `0`–`12` then the all-ones
row, the entries of row `j`; it is supported on the pivot columns
`0, 1, 2, 3, 7, 15, 16, 17, 19, 21, 25, 33, 37, 41`. -/
def bh49InvCode : Fin 49 → ℕ := fun j ↦
  match j.val with
  | 0 => 0b00111110101111
  | 1 => 0b00111110110111
  | 2 => 0b00111110111111
  | 3 => 0b00000000000100
  | 7 => 0b00000000000010
  | 15 => 0b10011110100001
  | 16 => 0b10111110100001
  | 17 => 0b01011111000000
  | 19 => 0b01000110000000
  | 21 => 0b00000100000000
  | 25 => 0b00000010000000
  | 33 => 0b00010000000000
  | 37 => 0b00010001000000
  | 41 => 0b00000000100000
  | _ => 0

/-- The right inverse as a matrix. -/
def bh49Inv : Matrix (Fin 49) (Fin 1 ⊕ Fin 13) F2 := Matrix.of fun j s ↦
  if Nat.testBit (bh49InvCode j) (13 - Sum.elim (fun _ ↦ 13) (fun r : Fin 13 ↦ r.val) s) then 1
  else 0

theorem bh49Full_mul_bh49Inv : bh49Full * bh49Inv = 1 := by
  ext i j
  revert j
  rcases i with i | i
  · fin_cases i
    decide +kernel
  · fin_cases i
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

/-- Rows of a matrix with a right inverse are linearly independent. -/
theorem linearIndependent_row_of_mul_eq_one {ρ ι : Type*} [Finite ρ] [Fintype ι]
    [DecidableEq ρ] {M : Matrix ρ ι F2} {N : Matrix ι ρ F2} (h : M * N = 1) :
    LinearIndependent F2 M.row := by
  have := Fintype.ofFinite ρ
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hv : g ᵥ* M = 0 := by
    ext j
    have := congrFun hg j
    simpa [vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have : g = g ᵥ* (M * N) := by rw [h, vecMul_one]
  rw [this, ← vecMul_vecMul, hv, zero_vecMul]
  rfl

/-- **The `[[49, 1, 5]]` triorthogonal matrix** of Bravyi–Haah (arXiv:1209.2426v1, Appendix
`app49`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_49_1_5> -/
def bh49 : TriorthogonalMatrix (Fin 1) (Fin 13) (Fin 49) where
  G₁ := bh49G₁
  G₀ := bh49G₀
  linearIndependent := by
    exact linearIndependent_row_of_mul_eq_one bh49Full_mul_bh49Inv
  even_stabilizer_weight := by decide +kernel
  odd_logical_weight := by decide +kernel
  even_pairwise_overlap := by decide +kernel
  even_triple_overlap := by decide +kernel

/-- `bh49` encodes one logical qubit. -/
theorem bh49_numLogical : bh49.toCSSCode.toStabCode.numLogical = 1 := by
  rw [TriorthogonalMatrix.numLogical_eq, Fintype.card_fin]

/-- The weight conditions of `Lemma 2` with trivial Clifford correction hold for uniform `T`:
stabilizer weights `≡ 0 (mod 8)`, overlaps with a stabilizer row `≡ 0 (mod 4)`, logical weight
`49 ≡ 1 (mod 8)`. -/
theorem bh49_isPureLogicalT : bh49.IsPureLogicalT (fun _ ↦ true) where
  toIsStabilizerBalanced := bh49.isStabilizerBalanced_true_of_dvd (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  logical_one j := by
    rw [signedWeight_true]
    have h : hammingNorm (bh49.G₁.row j) = 49 := by revert j; decide +kernel
    rw [h]
    rfl
  logical_pair_zero j₁ j₂ h := absurd (Subsingleton.elim j₁ j₂) h

/-- **The row space of `G₀` is triply even** (Bravyi–Haah, Appendix `app49`: "`|f| = 0 (mod 8)`
for any `f ∈ 𝒢₀`"). -/
theorem bh49_eight_dvd_C_X : ∀ x ∈ bh49.toCSSCode.C_X, 8 ∣ hammingNorm x := by
  intro x hx
  have h0 := bh49.signedWeight_add_zmod8 bh49_isPureLogicalT.toIsStabilizerBalanced 0 hx
  have hE : (∅ : Finset (Fin 1)).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  simp only [Matrix.zero_vecMul, zero_add, Pi.zero_apply, zero_ne_one, Finset.filter_false,
    Finset.sum_empty, hE, mul_zero, sub_zero] at h0
  rwa [signedWeight_true, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0

/-- **Transversal `T` is the logical `T` on the 49-qubit code** (Bravyi–Haah, Appendix
`app49`: "the Clifford operator `U` defined in Lemma 2 is the identity"). -/
theorem bh49_transversalT_logical (a : Fin 1 → F2) :
    Clifford.transversalSignedT (fun _ : Fin 49 ↦ true) *ᵥ bh49.logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (fun _ : Fin 49 ↦ true) : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) • bh49.logicalBasis a :=
  bh49.transversalT_logical bh49_isPureLogicalT a

/-! ### The distance -/

/-- Row `13` of `G` is the all-ones row. -/
theorem bh49Row_thirteen : ∀ q : Fin 49, bh49Row 13 q = 1 := by
  decide +kernel

/-- No column of `G₀` is zero. -/
theorem bh49G₀_col_ne_zero : ∀ i : Fin 49, ∃ r : Fin 13, bh49G₀ r i ≠ 0 := by
  decide +kernel

/-- Row `r` of `G` at column `i`, read off the printed code. -/
def codeBit (r i : ℕ) : Bool :=
  if h : r < 14 then (bh49Code ⟨r, h⟩).testBit (48 - i) else false

/-- The test that no three increasing columns of `G₀` sum to zero, on the printed codes. -/
def threeColOK : Bool :=
  (List.range 49).all fun i => (List.range 49).all fun j => !decide (i < j) ||
    (List.range 49).all fun k => !decide (j < k) ||
      (List.range 13).any fun r => codeBit r i ^^ codeBit r j ^^ codeBit r k

theorem threeColOK_eq : threeColOK = true := by decide +kernel

theorem bits_sum_ne_zero : ∀ a b c : Bool, (a ^^ b ^^ c) = true →
    (if a then 1 else 0 : F2) + (if b then 1 else 0) + (if c then 1 else 0) ≠ 0 := by
  decide

/-- No three distinct columns of `G₀` sum to zero (checked for increasing triples). -/
theorem bh49G₀_three_col_ne_zero : ∀ i j k : Fin 49, i < j → j < k →
    ∃ r : Fin 13, bh49G₀ r i + bh49G₀ r j + bh49G₀ r k ≠ 0 := by
  intro i j k hij hjk
  have h := threeColOK_eq
  simp only [threeColOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true] at h
  obtain ⟨r, hr, hb⟩ := ((h i i.isLt j j.isLt).resolve_left (by simp [hij]) k k.isLt).resolve_left
    (by simp [hjk])
  refine ⟨⟨r, hr⟩, ?_⟩
  have e : ∀ q : Fin 49, bh49G₀ ⟨r, hr⟩ q = if codeBit r q then 1 else 0 := fun q => by
    simp [bh49G₀, bh49Row, codeBit, show r < 14 by omega, Fin.castSucc]
  rw [e, e, e]
  exact bits_sum_ne_zero _ _ _ hb

private theorem three_col_ne_zero {i j k : Fin 49} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ r : Fin 13, bh49G₀ r i + bh49G₀ r j + bh49G₀ r k ≠ 0 := by
  have s12 : ∀ a b c : Fin 49, (∃ r : Fin 13, bh49G₀ r a + bh49G₀ r b + bh49G₀ r c ≠ 0) →
      ∃ r : Fin 13, bh49G₀ r b + bh49G₀ r a + bh49G₀ r c ≠ 0 :=
    fun a b c ⟨r, hr⟩ ↦ ⟨r, by rwa [add_comm (bh49G₀ r b)]⟩
  have s23 : ∀ a b c : Fin 49, (∃ r : Fin 13, bh49G₀ r a + bh49G₀ r b + bh49G₀ r c ≠ 0) →
      ∃ r : Fin 13, bh49G₀ r a + bh49G₀ r c + bh49G₀ r b ≠ 0 :=
    fun a b c ⟨r, hr⟩ ↦ ⟨r, by rwa [add_right_comm]⟩
  have H := bh49G₀_three_col_ne_zero
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact H i j k h1 h3
  · exact s23 _ _ _ (H i k j h2 h3)
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact s23 _ _ _ (s12 _ _ _ (H k i j h2 h1))
  · exact s12 _ _ _ (H j i k h1 h2)
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact s12 _ _ _ (s23 _ _ _ (H j k i h3 h2))
  · exact s12 _ _ _ (s23 _ _ _ (s12 _ _ _ (H k j i h3 h1)))

private theorem eq_faultVec_support (z : Fin 49 → F2) :
    z = F2.indicator (univ.filter fun q ↦ z q ≠ 0) := by
  ext q
  rcases F2.eq_zero_or_eq_one (z q) with h | h <;> simp [F2.indicator, h]

private theorem mulVec_faultVec_apply (r : Fin 13) (S : Finset (Fin 49)) :
    (bh49G₀ *ᵥ F2.indicator S) r = ∑ q ∈ S, bh49G₀ r q := by
  simp [mulVec, dotProduct, F2.indicator, Finset.sum_ite_mem]

/-- **The `Z`-distance is at least `5`** (Bravyi–Haah, Appendix `app49`, eq. `distance1`: the
minimum odd weight in `𝒢₀^⊥` is `5`): a `Z` error of weight at most `4` with trivial syndrome is
a stabilizer. -/
theorem bh49_zDistGE_five : bh49.toCSSCode.ZDistGE 5 := by
  intro z hz hlt
  by_contra hZ
  have hX := (TriorthogonalMatrix.mem_C_X_dual_iff bh49 z).1 hz
  have hG₁ := (TriorthogonalMatrix.notMem_C_Z_iff bh49 hz).1 hZ
  set S := univ.filter fun q ↦ z q ≠ 0 with hS
  have hzS := eq_faultVec_support z
  rw [← hS] at hzS
  have hcard : hammingNorm z = #S := by rw [hzS, F2.hammingNorm_indicator]
  have hodd : #S % 2 = 1 := by
    by_contra heven
    apply hG₁
    ext a
    rw [hzS]
    have hones : ∀ q, bh49G₁ a q = 1 := fun q ↦ bh49Row_thirteen q
    have : (bh49G₁ *ᵥ F2.indicator S) a = ∑ q ∈ S, (1 : F2) := by
      simp [mulVec, dotProduct, F2.indicator, Finset.sum_ite_mem, hones]
    change (bh49G₁ *ᵥ F2.indicator S) a = 0
    rw [this, sum_const, nsmul_eq_mul, mul_one]
    have h2 : 2 ∣ #S := by omega
    obtain ⟨c, hc⟩ := h2
    rw [hc]; push_cast
    rw [show (2 : F2) = 0 from rfl, zero_mul]
  have hX' : ∀ r, ∑ q ∈ S, bh49G₀ r q = 0 := fun r ↦ by
    rw [← mulVec_faultVec_apply, ← hzS]
    exact congrFun hX r
  have h13 : #S = 1 ∨ #S = 3 := by omega
  rcases h13 with h1 | h3
  · obtain ⟨i, hi⟩ := card_eq_one.1 h1
    obtain ⟨r, hr⟩ := bh49G₀_col_ne_zero i
    exact hr (by simpa [hi] using hX' r)
  · obtain ⟨i, j, k, hij, hik, hjk, hijk⟩ := card_eq_three.1 h3
    obtain ⟨r, hr⟩ := three_col_ne_zero hij hik hjk
    apply hr
    have := hX' r
    rw [hijk, sum_insert (by simp [hij, hik]), sum_pair hjk, ← add_assoc] at this
    exact this

/-- **The `Z`-distance is exactly `5`**: the columns `0, 1, 2, 15, 16` of `G₀` sum to zero, so
the weight-five `Z` error on these qubits is an undetected logical error. -/
theorem bh49_exists_logical_weight_five :
    ∃ z ∈ bh49.toCSSCode.C_X.dual, z ∉ bh49.toCSSCode.C_Z ∧ hammingNorm z = 5 := by
  refine ⟨F2.indicator {0, 1, 2, 15, 16}, ?_, ?_, ?_⟩
  · rw [TriorthogonalMatrix.mem_C_X_dual_iff]
    decide +kernel
  · rw [TriorthogonalMatrix.notMem_C_Z_iff]
    · decide +kernel
    · rw [TriorthogonalMatrix.mem_C_X_dual_iff]
      decide +kernel
  · rw [F2.hammingNorm_indicator]
    rfl

end BH49
