/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Designs.Hadamard
import FTQCLean.Classical.Designs.Combinatorial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hadamard designs

A Hadamard matrix of order `4 t` gives a symmetric `2`-`(4t - 1, 2t - 1, t - 1)` design.

* **Transpose** (`Hadamard.IsHadamard.transpose`). `H Hᵀ = n I` forces `Hᵀ H = n I`.
* **Normalisation** (`Hadamard.IsHadamard.normalize`). Multiplying rows and columns by signs keeps
  a Hadamard matrix Hadamard, so we may assume the first row and column are all `1`.
* **The design** (`Hadamard.isDesign_of_normalized`). For a normalised Hadamard matrix indexed by
  `Option κ` (`none` the first row and column), the blocks `{i : H_{ij} = 1}` for the columns
  `j ≠ none` form a `2`-`(4t - 1, 2t - 1, t - 1)` design on `κ`, with `4t - 1` distinct blocks.
  A column `j ≠ none` is orthogonal to the first, so it has `2t - 1` further entries `1`; and two
  rows `a ≠ b` have `H_{aj} = H_{bj} = 1` on a quarter of the columns
  (`Hadamard.four_mul_card_filter`), one of them `none`.
* **`3`-designs** (`Hadamard.isDesign3_of_normalized`). The rows `i ≠ none` of a normalised
  Hadamard matrix of order `4 t` and their negatives, read as sets of columns, form a
  `3`-`(4t, 2t, t - 1)` design with `8t - 2` blocks.
* **Families** (`Hadamard.exists_design_paley`, `Hadamard.exists_design_two_pow`). Paley's matrices
  give the symmetric `2`-`(p, (p - 1)/2, (p - 3)/4)` designs for primes `p ≡ 3 (mod 4)`, and
  Sylvester's give `2`-`(2^m - 1, 2^{m-1} - 1, 2^{m-2} - 1)` designs.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §5.
* M. Hall, *Combinatorial Theory*, 2nd ed., Wiley (1986), §14.
-/

open Finset Matrix

namespace Hadamard

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ}

/-- **The transpose of a Hadamard matrix is Hadamard.** -/
theorem IsHadamard.transpose (hH : IsHadamard H) : IsHadamard Hᵀ := by
  refine ⟨fun i j => hH.1 j i, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    ext i
    exact isEmptyElim i
  set A : Matrix ι ι ℚ := H.map (Int.castRingHom ℚ)
  have hn : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hA : A * Aᵀ = (Fintype.card ι : ℚ) • (1 : Matrix ι ι ℚ) := by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) hH.2
    simp only [Matrix.map_mul, transpose_map] at this
    rw [this]
    ext i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have h1 : A * ((Fintype.card ι : ℚ)⁻¹ • Aᵀ) = 1 := by
    rw [Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have h2 : ((Fintype.card ι : ℚ)⁻¹ • Aᵀ) * A = 1 := mul_eq_one_comm.1 h1
  have hAA : Aᵀ * A = (Fintype.card ι : ℚ) • (1 : Matrix ι ι ℚ) := by
    have := congrArg ((Fintype.card ι : ℚ) • ·) h2
    simpa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn] using this
  rw [transpose_transpose]
  ext i j
  have := congrFun (congrFun hAA i) j
  apply Int.cast_injective (α := ℚ)
  simp only [A, Matrix.mul_apply, transpose_apply, map_apply, Int.coe_castRingHom,
    Matrix.smul_apply, smul_eq_mul] at this ⊢
  push_cast
  rw [this]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **Reindexing a Hadamard matrix.** -/
theorem IsHadamard.reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (hH : IsHadamard H)
    (e : ι' ≃ ι) : IsHadamard (H.submatrix e e) := by
  refine ⟨fun i j => hH.1 _ _, ?_⟩
  rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ e.bijective, hH.2, Fintype.card_congr e]
  ext i j
  simp only [submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (e.injective.ne hij)]

section Normalize

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Normalise a Hadamard matrix indexed by `Option κ`: multiply row `i` by `H_{i,none}` and column
`j` by `H_{none,j} H_{none,none}`. -/
def normalize (H : Matrix (Option κ) (Option κ) ℤ) : Matrix (Option κ) (Option κ) ℤ :=
  of fun i j => H i none * H i j * (H none j * H none none)

theorem IsHadamard.normalize {H : Matrix (Option κ) (Option κ) ℤ} (hH : IsHadamard H) :
    IsHadamard (normalize H) := by
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [Hadamard.normalize, of_apply]
    rcases hH.1 i none with h1 | h1 <;> rcases hH.1 i j with h2 | h2 <;>
      rcases hH.1 none j with h3 | h3 <;> rcases hH.1 none none with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  · ext i k
    have hik := congrFun (congrFun hH.2 i) k
    simp only [Matrix.mul_apply, transpose_apply] at hik
    simp only [Hadamard.normalize, Matrix.mul_apply, transpose_apply, of_apply]
    have : ∀ j, H i none * H i j * (H none j * H none none) * (H k none * H k j *
        (H none j * H none none)) = H i none * H k none * (H i j * H k j) := fun j => by
      have h1 := mul_self_eq_one hH none j
      have h2 := mul_self_eq_one hH none none
      linear_combination (H i none * H k none * (H i j * H k j)) *
        (H none j * H none j * h2 + h1)
    simp only [this, ← mul_sum, hik]
    by_cases h : i = k
    · subst h
      simp [mul_self_eq_one hH i none]
    · simp [h]

theorem normalize_row (H : Matrix (Option κ) (Option κ) ℤ) (hH : IsHadamard H) (j : Option κ) :
    normalize H none j = 1 := by
  simp only [Hadamard.normalize, of_apply]
  have h1 := mul_self_eq_one hH none j
  have h2 := mul_self_eq_one hH none none
  linear_combination (H none j * H none j) * h2 + h1

theorem normalize_col (H : Matrix (Option κ) (Option κ) ℤ) (hH : IsHadamard H) (i : Option κ) :
    normalize H i none = 1 := by
  simp only [Hadamard.normalize, of_apply]
  have h1 := mul_self_eq_one hH i none
  have h2 := mul_self_eq_one hH none none
  linear_combination (H i none * H i none) * h2 + h1

end Normalize

/-! ### The design of a normalised Hadamard matrix -/

section Design

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : Matrix (Option κ) (Option κ) ℤ}

/-- The block of column `j`: the rows `i` with `H_{ij} = 1`. -/
def block (H : Matrix (Option κ) (Option κ) ℤ) (j : κ) : Finset κ :=
  univ.filter fun i => H (some i) (some j) = 1

/-- The blocks of all columns `j ≠ none`. -/
def blocks (H : Matrix (Option κ) (Option κ) ℤ) : Finset (Finset κ) := univ.image (block H)

omit [DecidableEq κ] in
theorem card_filter_option (p : Option κ → Prop) [DecidablePred p] :
    #(univ.filter p) = #(univ.filter fun i : κ => p (some i)) + if p none then 1 else 0 := by
  rw [card_filter, card_filter, Fintype.sum_option, add_comm]

theorem sum_eq_two_mul_card (hH : IsHadamard H) (j : Option κ) :
    ∑ i : κ, H (some i) j = 2 * #(univ.filter fun i : κ => H (some i) j = 1) - Fintype.card κ := by
  have : ∀ i : κ, H (some i) j = 2 * (if H (some i) j = 1 then 1 else 0) - 1 := fun i => by
    rcases hH.1 (some i) j with h | h <;> simp [h]
  rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum, card_filter]
  push_cast
  simp

theorem block_injective (hH : IsHadamard H) (hrow : ∀ j, H none j = 1) :
    Function.Injective (block H) := by
  intro j j' hjj
  by_contra hne
  have hcol := sum_mul_eq_zero hH.transpose (i := some j) (k := some j')
    (by simpa using hne)
  have heq : ∀ i, H i (some j) = H i (some j') := by
    intro i
    rcases i with _ | i
    · rw [hrow, hrow]
    · have := congrArg (fun s => i ∈ s) hjj
      simp only [block, mem_filter, mem_univ, true_and, eq_iff_iff] at this
      rcases hH.1 (some i) (some j) with h | h <;> rcases hH.1 (some i) (some j') with h' | h'
      · rw [h, h']
      · exact absurd (this.1 h) (by rw [h']; norm_num)
      · exact absurd (this.2 h') (by rw [h]; norm_num)
      · rw [h, h']
  simp only [transpose_apply, heq, mul_self_eq_one hH, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hcol
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hcol
  omega

/-- **A normalised Hadamard matrix of order `4 t` gives a `2`-`(4t - 1, 2t - 1, t - 1)` design**
with `4t - 1` blocks. -/
theorem isDesign_of_normalized (hH : IsHadamard H) (hrow : ∀ j, H none j = 1)
    (hcol : ∀ i, H i none = 1) {t : ℕ} (ht : Fintype.card κ + 1 = 4 * t) :
    Designs.IsDesign 2 (2 * t - 1) (t - 1) (blocks H) ∧ #(blocks H) = Fintype.card κ := by
  have hHT := hH.transpose
  refine ⟨⟨fun b hb => ?_, fun T hT => ?_⟩, ?_⟩
  · -- block sizes
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    have h0 := sum_mul_eq_zero hHT (i := some j) (k := none) (by simp)
    simp only [transpose_apply, hcol, mul_one, Fintype.sum_option, hrow] at h0
    rw [sum_eq_two_mul_card hH] at h0
    have : (2 * #(block H j) : ℤ) = Fintype.card κ - 1 := by
      simp only [block]
      linarith
    have h' : 2 * #(block H j) = Fintype.card κ - 1 := by omega
    omega
  · -- pair counts
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hT
    have h4 := four_mul_card_filter hH (a := none) (b := some a) (c := some b) (by simp)
      (by simp) (by simpa using hab)
    simp only [hrow, one_mul, Fintype.card_option] at h4
    rw [card_filter_option] at h4
    simp only [hcol, and_self, ite_true] at h4
    rw [blocks, filter_image, card_image_of_injective _ (block_injective hH hrow)]
    have : (univ.filter fun j : κ => {a, b} ⊆ block H j) =
        univ.filter fun j : κ => H (some a) (some j) = 1 ∧ H (some b) (some j) = 1 := by
      ext j
      simp [block, insert_subset_iff]
    rw [this]
    omega
  · rw [blocks, card_image_of_injective _ (block_injective hH hrow), card_univ]

end Design

/-! ### Hadamard `3`-designs -/

section Design3

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : Matrix (Option κ) (Option κ) ℤ}

/-- The block of row `i ≠ none` and sign `s`: the columns `j` with `H_{ij} = s`. -/
def block3 (H : Matrix (Option κ) (Option κ) ℤ) (p : κ × Bool) : Finset (Option κ) :=
  univ.filter fun j => H (some p.1) j = F2.boolSpin ℤ p.2

/-- The `2 (n - 1)` blocks of the rows `i ≠ none`, with both signs. -/
def blocks3 (H : Matrix (Option κ) (Option κ) ℤ) : Finset (Finset (Option κ)) :=
  univ.image (block3 H)

theorem eq_sgn_iff (hH : IsHadamard H) (i j : Option κ) (b : Bool) :
    H i j = F2.boolSpin ℤ b ↔ (H i j = 1 ↔ b = true) := by
  rcases hH.1 i j with h | h <;> cases b <;> simp [F2.boolSpin, h]

theorem block3_injective (hH : IsHadamard H) (hn : 0 < Fintype.card κ) :
    Function.Injective (block3 H) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ hii
  have hmem : ∀ j, H (some i) j = F2.boolSpin ℤ b ↔ H (some i') j = F2.boolSpin ℤ b' := fun j => by
    have := congrArg (fun s => j ∈ s) hii
    simpa [block3] using this
  -- the two rows are proportional: `H_i = F2.boolSpin ℤ b * F2.boolSpin ℤ b' * H_{i'}`
  have hprop : ∀ j, H (some i) j = F2.boolSpin ℤ b * F2.boolSpin ℤ b' * H (some i') j := by
    intro j
    have h1 : (H (some i) j = 1 ↔ b = true) ↔ (H (some i') j = 1 ↔ b' = true) :=
      (eq_sgn_iff hH _ j b).symm.trans ((hmem j).trans (eq_sgn_iff hH _ j b'))
    rcases hH.1 (some i) j with h | h <;> rcases hH.1 (some i') j with h' | h' <;>
      cases b <;> cases b' <;> simp_all [F2.boolSpin]
  by_cases hi : i = i'
  · subst hi
    obtain ⟨j0⟩ : Nonempty κ := Fintype.card_pos_iff.1 hn
    have := hprop (some j0)
    have hne : H (some i) (some j0) ≠ 0 := by rcases hH.1 (some i) (some j0) with h | h <;> simp [h]
    have hb : F2.boolSpin ℤ b * F2.boolSpin ℤ b' = 1 := by
      have h2 : (F2.boolSpin ℤ b * F2.boolSpin ℤ b' - 1) * H (some i) (some j0) = 0 := by
        linear_combination -this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hne)
    cases b <;> cases b' <;> simp only [F2.boolSpin] at hb <;> first | rfl | norm_num at hb
  · exfalso
    have horth := sum_mul_eq_zero hH (i := some i) (k := some i') (by simpa using hi)
    simp only [hprop, mul_assoc, mul_self_eq_one hH, mul_one] at horth
    rw [← mul_sum] at horth
    simp only [sum_const, card_univ, nsmul_eq_mul] at horth
    have hs : ∀ b, F2.boolSpin ℤ b ≠ 0 := fun b => by cases b <;> simp [F2.boolSpin]
    have : (Fintype.card (Option κ) : ℤ) ≠ 0 := by
      rw [Fintype.card_option]; positivity
    exact mul_ne_zero (hs b) (mul_ne_zero this (hs b')) horth

/-- **A normalised Hadamard matrix of order `4 t` gives a `3`-`(4t, 2t, t - 1)` design:** the
rows `i ≠ none` and their negatives, read as sets of columns. Three distinct columns have the
same sign in a quarter of the rows (`Hadamard.four_mul_card_filter` for `Hᵀ`), one of them the
all-ones row. -/
theorem isDesign3_of_normalized (hH : IsHadamard H) (hrow : ∀ j, H none j = 1)
    {t : ℕ} (ht : Fintype.card κ + 1 = 4 * t) :
    Designs.IsDesign 3 (2 * t) (t - 1) (blocks3 H) ∧
      #(blocks3 H) = 2 * Fintype.card κ := by
  have hHT := hH.transpose
  have hn : 0 < Fintype.card κ := by omega
  have hinj := block3_injective hH hn
  refine ⟨⟨fun b hb => ?_, fun T hT => ?_⟩, ?_⟩
  · obtain ⟨⟨i, s⟩, -, rfl⟩ := mem_image.1 hb
    -- row `i` is orthogonal to the all-ones row: `n/2` entries of each sign
    have h0 := sum_mul_eq_zero hH (i := some i) (k := none) (by simp)
    simp only [hrow, mul_one] at h0
    have hsplit : ∀ j, H (some i) j = 2 * (if H (some i) j =
      F2.boolSpin ℤ s then F2.boolSpin ℤ s else 0) - F2.boolSpin ℤ s :=
      fun j => by rcases hH.1 (some i) j with h | h <;> cases s <;> simp [F2.boolSpin, h]
    rw [sum_congr rfl fun j _ => hsplit j, sum_sub_distrib, ← mul_sum, ← sum_filter,
      sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h0
    have hss : F2.boolSpin ℤ s ≠ 0 := by cases s <;> simp [F2.boolSpin]
    have h1 : F2.boolSpin ℤ s * (2 * #(block3 H (i, s)) - Fintype.card (Option κ)) = 0 := by
      simp only [block3]
      linear_combination h0
    have h2 := (mul_eq_zero.1 h1).resolve_left hss
    rw [Fintype.card_option] at h2
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hT
    rw [blocks3, filter_image, card_image_of_injective _ hinj]
    have h4 := four_mul_card_filter hHT hab hac hbc
    have hnone : Hᵀ a none * Hᵀ b none = 1 ∧ Hᵀ a none * Hᵀ c none = 1 := by
      simp [hrow]
    rw [card_filter_option, ite_eq_left hnone, Fintype.card_option] at h4
    have : #(univ.filter fun p : κ × Bool => {a, b, c} ⊆ block3 H p) =
        #(univ.filter fun i : κ => Hᵀ a (some i) * Hᵀ b (some i) = 1 ∧
          Hᵀ a (some i) * Hᵀ c (some i) = 1) := by
      refine card_nbij' Prod.fst (fun i => (i, decide (H (some i) a = 1))) (fun p hp => ?_)
        (fun i hi => ?_) (fun p hp => ?_) (fun i _ => rfl)
      · obtain ⟨i, s⟩ := p
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        simp only [block3, insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ,
          true_and, transpose_apply] at hp ⊢
        rw [hp.1, hp.2.1, hp.2.2]
        cases s <;> simp [F2.boolSpin]
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
        simp only [block3, insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ,
          true_and, transpose_apply] at hi ⊢
        rcases hH.1 (some i) a with h | h <;> rw [h] at hi <;> simp [F2.boolSpin, h] at hi ⊢ <;>
          omega
      · obtain ⟨i, s⟩ := p
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
        simp only [block3, insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ,
          true_and] at hp
        simp only [Prod.mk.injEq, true_and, hp.1]
        cases s <;> simp [F2.boolSpin]
    rw [this]
    have key : ∀ m : ℕ, 4 * (m + 1) = 4 * t → m = t - 1 := fun m hm => by omega
    exact key _ (h4.trans ht)
  · rw [blocks3, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_bool,
      mul_comm]

end Design3

/-! ### Families of Hadamard designs -/

/-- **Hadamard designs exist for every Hadamard order:** if there is a Hadamard matrix of order
`4 t ≥ 4`, there is a symmetric `2`-`(4t - 1, 2t - 1, t - 1)` design. -/
theorem exists_design {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ}
    (hH : IsHadamard H) {t : ℕ} (ht : Fintype.card ι = 4 * t) (ht1 : 1 ≤ t) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Finset (Finset κ)),
      Fintype.card κ = 4 * t - 1 ∧ #B = 4 * t - 1 ∧ Designs.IsDesign 2 (2 * t - 1) (t - 1) B := by
  have hc : Fintype.card (Option (Fin (4 * t - 1))) = Fintype.card ι := by
    rw [Fintype.card_option, Fintype.card_fin, ht]
    omega
  let e : Option (Fin (4 * t - 1)) ≃ ι := Fintype.equivOfCardEq hc
  have hH' := (hH.reindex e).normalize
  obtain ⟨hD, hB⟩ := isDesign_of_normalized hH' (normalize_row _ (hH.reindex e))
    (normalize_col _ (hH.reindex e)) (t := t) (by rw [Fintype.card_fin]; omega)
  refine ⟨Fin (4 * t - 1), inferInstance, inferInstance, _, Fintype.card_fin _, ?_, hD⟩
  rw [hB, Fintype.card_fin]

/-- **Hadamard `3`-designs exist for every Hadamard order:** if there is a Hadamard matrix of
order `4 t ≥ 4`, there is a `3`-`(4t, 2t, t - 1)` design with `8t - 2` blocks. -/
theorem exists_design3 {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ}
    (hH : IsHadamard H) {t : ℕ} (ht : Fintype.card ι = 4 * t) (ht1 : 1 ≤ t) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Finset (Finset κ)),
      Fintype.card κ = 4 * t ∧ #B = 8 * t - 2 ∧ Designs.IsDesign 3 (2 * t) (t - 1) B := by
  have hc : Fintype.card (Option (Fin (4 * t - 1))) = Fintype.card ι := by
    rw [Fintype.card_option, Fintype.card_fin, ht]
    omega
  let e : Option (Fin (4 * t - 1)) ≃ ι := Fintype.equivOfCardEq hc
  have hH' := (hH.reindex e).normalize
  obtain ⟨hD, hB⟩ := isDesign3_of_normalized hH' (normalize_row _ (hH.reindex e)) (t := t)
    (by rw [Fintype.card_fin]; omega)
  refine ⟨Option (Fin (4 * t - 1)), inferInstance, inferInstance, _, ?_, ?_, hD⟩
  · rw [Fintype.card_option, Fintype.card_fin]
    omega
  · rw [hB, Fintype.card_fin]
    omega

/-- **Paley difference-set designs:** for a prime `p ≡ 3 (mod 4)` there is a symmetric
`2`-`(p, (p - 1)/2, (p - 3)/4)` design. -/
theorem exists_design_paley {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Finset (Finset κ)),
      Fintype.card κ = p ∧ #B = p ∧ Designs.IsDesign 2 ((p - 1) / 2) ((p - 3) / 4) B := by
  obtain ⟨κ, i1, i2, B, h1, h2, h3⟩ := exists_design (isHadamard_paley hp) (t := (p + 1) / 4)
    (by rw [Fintype.card_option, ZMod.card]; omega) (by omega)
  refine ⟨κ, i1, i2, B, by omega, by omega, ?_⟩
  rwa [show (p - 1) / 2 = 2 * ((p + 1) / 4) - 1 by omega,
    show (p - 3) / 4 = (p + 1) / 4 - 1 by omega]

/-- **Sylvester's Hadamard designs:** for `m ≥ 2` there is a symmetric
`2`-`(2^m - 1, 2^{m-1} - 1, 2^{m-2} - 1)` design. -/
theorem exists_design_two_pow {m : ℕ} (hm : 2 ≤ m) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Finset (Finset κ)),
      Fintype.card κ = 2 ^ m - 1 ∧ #B = 2 ^ m - 1 ∧
        Designs.IsDesign 2 (2 ^ (m - 1) - 1) (2 ^ (m - 2) - 1) B := by
  obtain ⟨ι, i1, i2, K, hK, hKH⟩ := exists_two_pow m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h4 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  obtain ⟨κ, j1, j2, B, h1, h2, h3⟩ := exists_design hKH (t := 2 ^ n) (by rw [hK, h4])
    Nat.one_le_two_pow
  refine ⟨κ, j1, j2, B, by rw [h1, h4], by rw [h2, h4], ?_⟩
  rwa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, pow_succ,
    mul_comm (2 ^ n) 2]

end Hadamard
