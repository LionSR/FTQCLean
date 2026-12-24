/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomLocalCodesExist
import FTQCLean.Classical.RandomProductExpansion

/-!
# Random local codes are product-expanding

This file works in the quantum Tanner regime of `FTQCLean.Classical.RandomLocalCodesExist`:
length `n` with `s⁸ ≤ n ≤ 2 s⁸`, `k = n / 4` rows, over `𝔽₂`. There, the random local codes
`C_A = ofGenerator G` and `C_B = ofCheck H` are `ρ`-product-expanding with `ρ = 1 / (2 s²)`,
and so are their duals `ofCheck G` and `ofGenerator H`. This holds for all pairs `(G, H)` except
a small fraction. The decoders need `ρ s⁴` large (`hbig`), so the length-dependent `ρ` is
enough.

The proof follows Kalachev–Panteleev, *Two-sided robustly testable codes*, Theorem 1, with the
probabilistic Lemma 4 repaired (`FTQCLean.Classical.RandomProductExpansion`). The four codes are
`(4 s⁷, k / 2)`-sparse-generic, and no dual tensor word of weight at most `4 s¹⁴` has rank above
`k / 2` (`LinearCode.PEPair`). Then the deterministic theorem
`LinearCode.isProductExpanding_of_sparseGeneric` applies with `b = 2 s⁷` and `w = 4 s¹⁴`. These
scales are twice those needed at length `s⁸`, so that `ρ = 1 / (2 s²)` holds up to length
`2 s⁸`.

## Main results

* `LinearCode.PEPair`, `LinearCode.PEPair.pe`, `LinearCode.PEPair.pe'`.
* `LinearCode.card_not_pePair_le`: at most `6 / 32` of the pairs fail to be product-expanding.
* `LinearCode.exists_good_localCodes_pe`: local codes with every property of
  `GoodLocalCodes`, and product-expanding with `ρ = 1 / (2 s²)` together with their duals.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

universe u

/-- The sparsity scale `a = 4 s⁷`. -/
def peSparse (s : ℕ) : ℕ := 4 * s ^ 7

/-- The rank threshold `t = k / 2`, for `k = n / 4` rows. -/
def peRank (n : ℕ) : ℕ := qtRows n / 2

/-- The weight threshold `w = 4 s¹⁴`. -/
def peWeight (s : ℕ) : ℕ := 4 * s ^ 14

/-- The product-expansion constant `ρ = 1 / (2 s²)`. -/
noncomputable def peRho (s : ℕ) : ℝ := 1 / (2 * (s : ℝ) ^ 2)

variable {A B : Type u} [Fintype A] [Fintype B]

/-- **Product expansion at length `n ≤ 2 s⁸`.** Two `(4 s⁷, t)`-sparse-generic codes of length
`n ≤ 2 s⁸`, with `t ≥ 1` and no dual tensor word of weight at most `4 s¹⁴` of column rank above
`t`, are `1 / (2 s²)`-product-expanding. -/
theorem isProductExpanding_peRho {s t n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {C₁ : LinearCode F2 A}
    {C₂ : LinearCode F2 B} (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hn' : n ≤ 2 * s ^ 8)
    (h₁ : IsSparseGeneric C₁ (peSparse s) t) (h₂ : IsSparseGeneric C₂ (peSparse s) t)
    (hrank : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ peWeight s →
      finrank F2 (colSpace x) ≤ t) :
    IsProductExpanding C₁ C₂ (peRho s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : (n : ℝ) ≤ 2 * (s : ℝ) ^ 8 := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine isProductExpanding_of_sparseGeneric (b := 2 * s ^ 7) (w := 4 * s ^ 14) h₁ h₂ ht
    (by unfold peSparse; omega) ?_
    (fun x hx hw => ⟨hrank x hx hw, by rw [finrank_rowSpace]; exact hrank x hx hw⟩)
    (by unfold peRho; positivity) ?_ ?_
  · have : 4 * s ^ 14 = 2 * s ^ 7 * (2 * s ^ 7) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · rw [hA, hB, peRho]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h6 : (s : ℝ) ^ 6 ≤ s ^ 7 := pow_le_pow_right₀ (by exact_mod_cast hs) (by norm_num)
    have : (n : ℝ) + n ≤ 2 * s ^ 2 * (2 * s ^ 6) := by nlinarith
    nlinarith [sq_nonneg (s : ℝ), pow_pos hs0 2]
  · rw [hA, hB, peRho]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hnn : (n : ℝ) * n ≤ (2 * (s : ℝ) ^ 8) * (2 * s ^ 8) := mul_le_mul hn hn hn0 (by positivity)
    have : (2 : ℝ) * n * n ≤ 2 * s ^ 2 * (4 * s ^ 14) := by nlinarith
    nlinarith [pow_pos hs0 2, pow_pos hs0 14]

/-- **Product-expanding random pairs.** The four local codes are sparse-generic, and no light
word of either dual tensor code has high rank. -/
structure PEPair (s n : ℕ) (G : Matrix (Fin (qtRows n)) A F2)
    (H : Matrix (Fin (qtRows n)) B F2) : Prop where
  genG : IsSparseGeneric (ofGenerator G) (peSparse s) (peRank n)
  chkH : IsSparseGeneric (ofCheck H) (peSparse s) (peRank n)
  chkG : IsSparseGeneric (ofCheck G) (peSparse s) (peRank n)
  genH : IsSparseGeneric (ofGenerator H) (peSparse s) (peRank n)
  rank : ∀ x ∈ dualTensor (ofGenerator G) (ofCheck H), hammingNorm x ≤ peWeight s →
    finrank F2 (colSpace x) ≤ peRank n
  rank' : ∀ y ∈ dualTensor (ofGenerator H) (ofCheck G), hammingNorm y ≤ peWeight s →
    finrank F2 (colSpace y) ≤ peRank n

namespace PEPair

variable {s n : ℕ} {G : Matrix (Fin (qtRows n)) A F2} {H : Matrix (Fin (qtRows n)) B F2}

/-- `C_A = ofGenerator G` and `C_B = ofCheck H` are product-expanding. -/
theorem pe (h : PEPair s n G H) (hs : 1 ≤ s) (ht : 1 ≤ peRank n) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) (hn' : n ≤ 2 * s ^ 8) :
    IsProductExpanding (ofGenerator G) (ofCheck H) (peRho s) :=
  isProductExpanding_peRho hs ht hA hB hn' h.genG h.chkH h.rank

/-- The duals `C_A^⊥ = ofCheck G` and `C_B^⊥ = ofGenerator H` are product-expanding. -/
theorem pe' (h : PEPair s n G H) (hs : 1 ≤ s) (ht : 1 ≤ peRank n) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) (hn' : n ≤ 2 * s ^ 8) :
    IsProductExpanding (ofGenerator G).dual (ofCheck H).dual (peRho s) := by
  rw [dual_ofGenerator, dual_ofCheck]
  exact (isProductExpanding_peRho hs ht hB hA hn' h.genH h.chkG h.rank').symm

end PEPair

/-! ### Counting -/

/-- A geometric sum: if the `d`-th term is at most `2^{M - d - 6}`, the sum over `1 ≤ d ≤ t`
is at most `2^M / 32`. -/
theorem sum_mul_le_of_term (M t : ℕ) (f : ℕ → ℕ)
    (hf : ∀ d ∈ Icc 1 t, f d * 2 ^ (d + 6) ≤ 2 ^ M) :
    (∑ d ∈ Icc 1 t, f d) * 32 ≤ 2 ^ M := by
  have hterm : ∀ d ∈ Icc 1 t, (f d : ℝ) ≤ 2 ^ M / 64 * (1 / 2) ^ d := by
    intro d hd
    have := hf d hd
    rw [one_div_pow, mul_one_div, div_div, le_div_iff₀ (by positivity)]
    have e : (64 : ℝ) * 2 ^ d = 2 ^ (d + 6) := by rw [pow_add]; norm_num; ring
    rw [e]
    exact_mod_cast this
  have hsub : Icc 1 t ⊆ range (t + 1) := fun d hd => by
    rw [mem_Icc] at hd; rw [mem_range]; omega
  have hsum : (∑ d ∈ Icc 1 t, (f d : ℝ)) ≤ 2 ^ M / 64 * 2 := by
    calc (∑ d ∈ Icc 1 t, (f d : ℝ)) ≤ ∑ d ∈ Icc 1 t, 2 ^ M / 64 * (1 / 2 : ℝ) ^ d :=
          sum_le_sum hterm
      _ ≤ ∑ d ∈ range (t + 1), 2 ^ M / 64 * (1 / 2 : ℝ) ^ d :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 2 ^ M / 64 * ∑ d ∈ range (t + 1), (1 / 2 : ℝ) ^ d := (mul_sum _ _ _).symm
      _ ≤ 2 ^ M / 64 * 2 := by gcongr; exact sum_geometric_two_le _
  have : ((∑ d ∈ Icc 1 t, f d) * 32 : ℝ) ≤ 2 ^ M := by push_cast; linarith
  exact_mod_cast this

/-- The term estimate for random kernels. -/
theorem term_check_le {c n k t d V : ℕ} (hV : V ≤ 2 ^ c) (hck : 4 * c + 16 ≤ k)
    (ht : 2 * t ≤ k) (hkn : k ≤ n) (hd : d ∈ Icc 1 t) :
    V ^ d * ((2 ^ d) ^ ((d + 1) / 2) * (2 ^ (n - (d + 1) / 2)) ^ k) * 2 ^ (d + 6) ≤
      2 ^ (n * k) := by
  rw [mem_Icc] at hd
  set j := (d + 1) / 2
  have hj1 : 1 ≤ j := by omega
  have hdj : d ≤ 2 * j := by omega
  have hjn : j ≤ n := by omega
  calc V ^ d * ((2 ^ d) ^ j * (2 ^ (n - j)) ^ k) * 2 ^ (d + 6)
      ≤ (2 ^ c) ^ d * ((2 ^ d) ^ j * (2 ^ (n - j)) ^ k) * 2 ^ (d + 6) := by gcongr
    _ = 2 ^ (c * d + d * j + (n - j) * k + (d + 6)) := by
        simp only [← pow_mul, ← pow_add, add_assoc]
    _ ≤ 2 ^ (n * k) := by
        apply Nat.pow_le_pow_right two_pos
        have e0 : (n - j) * k + j * k = n * k := by rw [← add_mul, Nat.sub_add_cancel hjn]
        have e1 : c * d ≤ c * (2 * j) := Nat.mul_le_mul_left _ hdj
        have e2 : d * j ≤ t * j := Nat.mul_le_mul_right _ hd.2
        have e3 : 2 * t * j ≤ k * j := Nat.mul_le_mul_right _ ht
        have e4 : (4 * c + 16) * j ≤ k * j := Nat.mul_le_mul_right _ hck
        nlinarith

/-- The term estimate for random row spaces. -/
theorem term_gen_le {c n k t d V : ℕ} (hV : V ≤ 2 ^ c) (hck : 4 * c + 16 ≤ k)
    (ht : 2 * t ≤ k) (hkn : 4 * k ≤ n) (hd : d ∈ Icc 1 t) :
    V ^ d * ((2 ^ d) ^ ((d + 1) / 2) * ((2 ^ k) ^ ((d + 1) / 2) *
      2 ^ (n * (k - (d + 1) / 2)))) * 2 ^ (d + 6) ≤ 2 ^ (n * k) := by
  rw [mem_Icc] at hd
  set j := (d + 1) / 2
  have hj1 : 1 ≤ j := by omega
  have hdj : d ≤ 2 * j := by omega
  have hjk : j ≤ k := by omega
  calc V ^ d * ((2 ^ d) ^ j * ((2 ^ k) ^ j * 2 ^ (n * (k - j)))) * 2 ^ (d + 6)
      ≤ (2 ^ c) ^ d * ((2 ^ d) ^ j * ((2 ^ k) ^ j * 2 ^ (n * (k - j)))) * 2 ^ (d + 6) := by
        gcongr
    _ = 2 ^ (c * d + d * j + (k * j + n * (k - j)) + (d + 6)) := by
        simp only [← pow_mul, ← pow_add, add_assoc]
    _ ≤ 2 ^ (n * k) := by
        apply Nat.pow_le_pow_right two_pos
        have e0 : n * (k - j) + n * j = n * k := by rw [← mul_add, Nat.sub_add_cancel hjk]
        have e1 : c * d ≤ c * (2 * j) := Nat.mul_le_mul_left _ hdj
        have e2 : d * j ≤ t * j := Nat.mul_le_mul_right _ hd.2
        have e3 : 2 * t * j ≤ k * j := Nat.mul_le_mul_right _ ht
        have e4 : (4 * c + 16) * j ≤ k * j := Nat.mul_le_mul_right _ hck
        have e5 : 4 * k * j ≤ n * j := Nat.mul_le_mul_right _ hkn
        nlinarith

namespace QtRegime

variable {s D n : ℕ} (h : QtRegime s D)

include h

theorem log_le : 32768 * (Nat.log 2 s + 1) ≤ s := by
  have := h.1; have := h.2
  nlinarith

omit h in
theorem pow_eight_succ_le : s ^ 8 + 1 ≤ 2 ^ (8 * (Nat.log 2 s + 1)) := by
  have hlt : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have : s ^ 8 < 2 ^ (8 * (Nat.log 2 s + 1)) := by
    calc s ^ 8 < (2 ^ (Nat.log 2 s + 1)) ^ 8 := Nat.pow_lt_pow_left hlt (by norm_num)
      _ = _ := by rw [← pow_mul, mul_comm]
  omega

omit h in
/-- Words of weight at most `4 s⁷` and length `n ≤ 2 s⁸`: at most `2^{(32 L + 4) s⁷}`. -/
theorem ball_sparse_le (hn' : n ≤ 2 * s ^ 8) :
    hammingBallCard 2 n (peSparse s) ≤ 2 ^ ((32 * (Nat.log 2 s + 1) + 4) * s ^ 7) := by
  have hn1 : n + 1 ≤ 2 ^ (8 * (Nat.log 2 s + 1) + 1) := by
    have := pow_eight_succ_le (s := s)
    rw [pow_succ]; omega
  refine (hammingBallCard_two_le _ _).trans ?_
  refine (Nat.pow_le_pow_left hn1 _).trans (le_of_eq ?_)
  rw [← pow_mul, peSparse]; ring_nf

omit h in
/-- Words of weight at most `4 s¹⁴` and length `n² ≤ 4 s¹⁶`: at most `2^{(64 L + 8) s¹⁴}`. -/
theorem ball_weight_le (hn' : n ≤ 2 * s ^ 8) :
    hammingBallCard 2 (n * n) (peWeight s) ≤ 2 ^ ((64 * (Nat.log 2 s + 1) + 8) * s ^ 14) := by
  set L := Nat.log 2 s + 1
  have hsL : n * n + 1 ≤ 2 ^ (16 * L + 2) := by
    have hlt : s < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
    have h16 : s ^ 16 < 2 ^ (16 * L) := by
      calc s ^ 16 < (2 ^ L) ^ 16 := Nat.pow_lt_pow_left hlt (by norm_num)
        _ = 2 ^ (16 * L) := by rw [← pow_mul, mul_comm]
    have : n * n ≤ 4 * s ^ 16 := by
      calc n * n ≤ (2 * s ^ 8) * (2 * s ^ 8) := Nat.mul_le_mul hn' hn'
        _ = 4 * s ^ 16 := by ring
    have e : 2 ^ (16 * L + 2) = 4 * 2 ^ (16 * L) := by rw [pow_add]; ring
    omega
  refine (hammingBallCard_two_le _ _).trans ?_
  refine (Nat.pow_le_pow_left hsL _).trans (le_of_eq ?_)
  rw [← pow_mul, peWeight]; ring_nf

theorem four_mul_le_rows (hn : s ^ 8 ≤ n) :
    4 * ((32 * (Nat.log 2 s + 1) + 4) * s ^ 7) + 16 ≤ qtRows n := by
  have hL := h.log_le
  set L := Nat.log 2 s + 1
  have hs7 : 1 ≤ s ^ 7 := Nat.one_le_pow _ _ (by omega)
  unfold qtRows
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : (512 * L + 128) * s ^ 7 ≤ s * s ^ 7 := Nat.mul_le_mul_right _ (by omega)
  have h2 : s * s ^ 7 = s ^ 8 := by ring
  nlinarith

theorem rank_pos (hn : s ^ 8 ≤ n) : 1 ≤ peRank n := by
  have := h.four_mul_le_rows hn; unfold peRank; omega

theorem highRank_exp (hn : s ^ 8 ≤ n) :
    (64 * (Nat.log 2 s + 1) + 8) * s ^ 14 + 6 ≤ qtRows n * ((peRank n + 1) / 2) := by
  have hk := h.four_mul_le_rows hn
  set L := Nat.log 2 s + 1
  set k := qtRows n
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have hLs : s ^ 7 ≤ L * s ^ 7 := Nat.le_mul_of_pos_left _ hL
  have e : 4 * ((32 * L + 4) * s ^ 7) = 128 * (L * s ^ 7) + 16 * s ^ 7 := by ring
  have hj : s ^ 7 ≤ (peRank n + 1) / 2 := by
    unfold peRank
    omega
  have hk' : (64 * L + 8) * s ^ 7 + 6 ≤ k := by
    have e' : (64 * L + 8) * s ^ 7 = 64 * (L * s ^ 7) + 8 * s ^ 7 := by ring
    omega
  calc (64 * L + 8) * s ^ 14 + 6 ≤ ((64 * L + 8) * s ^ 7 + 6) * s ^ 7 := by
        have e : ((64 * L + 8) * s ^ 7 + 6) * s ^ 7 = (64 * L + 8) * s ^ 14 + 6 * s ^ 7 := by
          ring
        have : 1 ≤ s ^ 7 := Nat.one_le_pow _ _ (by have := h.s_ge; omega)
        omega
    _ ≤ k * ((peRank n + 1) / 2) := Nat.mul_le_mul hk' hj

end QtRegime

variable {s D n : ℕ}

open scoped Classical in
/-- Few random kernels of length `n ≤ 2 s⁸` fail sparse genericity. -/
theorem card_not_sparseGeneric_ofCheck_regime_le [DecidableEq A] (h : QtRegime s D)
    (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8) (hA : Fintype.card A = n) :
    #{H : Matrix (Fin (qtRows n)) A F2 | ¬ IsSparseGeneric (ofCheck H) (peSparse s) (peRank n)} *
      32 ≤ 2 ^ (n * qtRows n) := by
  obtain ⟨M, hM, hMe⟩ : ∃ M, M ≤ _ ∧ #{H : Matrix (Fin (qtRows n)) A F2 |
      ¬ IsSparseGeneric (ofCheck H) (peSparse s) (peRank n)} = M :=
    ⟨_, card_not_sparseGeneric_ofCheck_le (K := F2) (ι := A) (κ := Fin (qtRows n)) _ _,
      by congr!⟩
  rw [hMe]
  refine (Nat.mul_le_mul_right _ hM).trans ?_
  simp only [ZMod.card, Fintype.card_fin, hA]
  refine sum_mul_le_of_term _ _ _ fun d hd => term_check_le (QtRegime.ball_sparse_le hn')
    (h.four_mul_le_rows hn) (by unfold peRank; omega) ?_ hd
  unfold qtRows; omega

open scoped Classical in
/-- Few random row spaces of length `n ≤ 2 s⁸` fail sparse genericity. -/
theorem card_not_sparseGeneric_ofGenerator_regime_le [DecidableEq A] (h : QtRegime s D)
    (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8) (hA : Fintype.card A = n) :
    #{G : Matrix (Fin (qtRows n)) A F2 |
        ¬ IsSparseGeneric (ofGenerator G) (peSparse s) (peRank n)} * 32 ≤
      2 ^ (n * qtRows n) := by
  obtain ⟨M, hM, hMe⟩ : ∃ M, M ≤ _ ∧ #{G : Matrix (Fin (qtRows n)) A F2 |
      ¬ IsSparseGeneric (ofGenerator G) (peSparse s) (peRank n)} = M :=
    ⟨_, card_not_sparseGeneric_ofGenerator_le (K := F2) (ι := A) (κ := Fin (qtRows n)) _ _,
      by congr!⟩
  rw [hMe]
  refine (Nat.mul_le_mul_right _ hM).trans ?_
  simp only [ZMod.card, Fintype.card_fin, hA]
  refine sum_mul_le_of_term _ _ _ fun d hd => term_gen_le (QtRegime.ball_sparse_le hn')
    (h.four_mul_le_rows hn) (by unfold peRank; omega) ?_ hd
  unfold qtRows; omega

open scoped Classical in
/-- Few random pairs have a light high-rank word in `ofGenerator G ⊞ ofCheck H`. -/
theorem card_highRank_regime_le [DecidableEq A] [DecidableEq B] (h : QtRegime s D)
    (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) :
    #{p : Matrix (Fin (qtRows n)) A F2 × Matrix (Fin (qtRows n)) B F2 |
        ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm x ≤ peWeight s ∧ peRank n < finrank F2 (colSpace x)} * 32 ≤
      2 ^ (2 * (n * qtRows n)) := by
  set k := qtRows n
  set j₀ := (peRank n + 1) / 2
  set L := Nat.log 2 s + 1
  have hk := h.four_mul_le_rows hn
  have hbound := card_exists_highRank_le (K := F2) (κ₁ := Fin k) (κ₂ := Fin k) (ι₁ := A)
    (ι₂ := B) (peWeight s) (peRank n) (2 ^ (k * j₀)) (2 * 2 ^ (2 * (n * k))) fun x hx => by
      have := card_mem_dualTensor_mul_le (K := F2) (κ₁ := Fin k) (κ₂ := Fin k) x hA hB
        (Fintype.card_fin _) (Fintype.card_fin _) (by unfold k qtRows; omega)
        (by unfold peRank; omega) hx
      simpa only [ZMod.card] using this
  simp only [ZMod.card, hA, hB] at hbound
  obtain ⟨M, hM, hMe⟩ : ∃ M, M * 2 ^ (k * j₀) ≤ _ ∧
      #{p : Matrix (Fin k) A F2 × Matrix (Fin k) B F2 |
        ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm x ≤ peWeight s ∧ peRank n < finrank F2 (colSpace x)} = M :=
    ⟨_, hbound, by congr!⟩
  rw [hMe]
  have hball := QtRegime.ball_weight_le (s := s) hn'
  have hexp := h.highRank_exp hn
  set W := (64 * L + 8) * s ^ 14
  have h1 : M * 2 ^ (W + 6) ≤ M * 2 ^ (k * j₀) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hexp)
  have h2 : M * 2 ^ (k * j₀) ≤ 2 ^ W * (2 * 2 ^ (2 * (n * k))) :=
    hM.trans (Nat.mul_le_mul_right _ hball)
  have h3 : M * 32 * (2 ^ W * 2) ≤ 2 ^ (2 * (n * k)) * (2 ^ W * 2) := by
    have e1 : M * 2 ^ (W + 6) = M * 32 * (2 ^ W * 2) := by rw [pow_add]; ring
    have e2 : 2 ^ W * (2 * 2 ^ (2 * (n * k))) = 2 ^ (2 * (n * k)) * (2 ^ W * 2) := by ring
    rw [← e1, ← e2]; exact h1.trans h2
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

open scoped Classical in
/-- **Most random pairs are product-expanding.** At most `6 / 32` of the pairs of
`n / 4 × n` matrices over `𝔽₂` fail `PEPair`. -/
theorem card_not_pePair_le [DecidableEq A] [DecidableEq B] (h : QtRegime s D)
    (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) :
    #{p : Matrix (Fin (qtRows n)) A F2 × Matrix (Fin (qtRows n)) B F2 | ¬ PEPair s n p.1 p.2} *
      32 ≤ 6 * (Fintype.card (Matrix (Fin (qtRows n)) A F2) *
        Fintype.card (Matrix (Fin (qtRows n)) B F2)) := by
  set k := qtRows n
  set MA := Matrix (Fin k) A F2
  set MB := Matrix (Fin k) B F2
  have hMA : Fintype.card MA = 2 ^ (n * k) := by
    rw [card_matrix, ZMod.card, hA, Fintype.card_fin]
  have hMB : Fintype.card MB = 2 ^ (n * k) := by
    rw [card_matrix, ZMod.card, hB, Fintype.card_fin]
  set E1 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofGenerator p.1) (peSparse s) (peRank n)}
  set E2 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofCheck p.2) (peSparse s) (peRank n)}
  set E3 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofCheck p.1) (peSparse s) (peRank n)}
  set E4 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofGenerator p.2) (peSparse s) (peRank n)}
  set E5 : Finset (MA × MB) := {p | ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
    hammingNorm x ≤ peWeight s ∧ peRank n < finrank F2 (colSpace x)}
  set E6 : Finset (MA × MB) := {p | ∃ y ∈ dualTensor (ofGenerator p.2) (ofCheck p.1),
    hammingNorm y ≤ peWeight s ∧ peRank n < finrank F2 (colSpace y)}
  have hsub : ({p : MA × MB | ¬ PEPair s n p.1 p.2} : Finset _) ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ (E5 ∪ E6) := by
    intro p hp
    simp only [E1, E2, E3, E4, E5, E6, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
    by_contra hall
    simp only [not_or, not_not, not_exists, not_and, not_lt] at hall
    exact hp ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2.1, hall.2.2⟩
  have hM : 2 ^ (2 * (n * k)) = Fintype.card MA * Fintype.card MB := by
    rw [hMA, hMB, ← pow_add, two_mul]
  have b1 : #E1 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    have h1 : #E1 ≤ #{G : MA | ¬ IsSparseGeneric (ofGenerator G) (peSparse s) (peRank n)} *
        Fintype.card MB := card_filter_fst_le _ fun _ h => h
    have h2 := card_not_sparseGeneric_ofGenerator_regime_le (A := A) h hn hn' hA
    rw [← hMA] at h2
    refine le_trans (Nat.mul_le_mul_right 32 h1) ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ h2
  have b3 : #E3 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    have h1 : #E3 ≤ #{G : MA | ¬ IsSparseGeneric (ofCheck G) (peSparse s) (peRank n)} *
        Fintype.card MB := card_filter_fst_le _ fun _ h => h
    have h2 := card_not_sparseGeneric_ofCheck_regime_le (A := A) h hn hn' hA
    rw [← hMA] at h2
    refine le_trans (Nat.mul_le_mul_right 32 h1) ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ h2
  have b2 : #E2 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    have h1 : #E2 ≤ Fintype.card MA *
        #{H : MB | ¬ IsSparseGeneric (ofCheck H) (peSparse s) (peRank n)} :=
      card_filter_snd_le _ fun _ h => h
    have h2 := card_not_sparseGeneric_ofCheck_regime_le (A := B) h hn hn' hB
    rw [← hMB] at h2
    refine le_trans (Nat.mul_le_mul_right 32 h1) ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  have b4 : #E4 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    have h1 : #E4 ≤ Fintype.card MA *
        #{H : MB | ¬ IsSparseGeneric (ofGenerator H) (peSparse s) (peRank n)} :=
      card_filter_snd_le _ fun _ h => h
    have h2 := card_not_sparseGeneric_ofGenerator_regime_le (A := B) h hn hn' hB
    rw [← hMB] at h2
    refine le_trans (Nat.mul_le_mul_right 32 h1) ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  have b5 : #E5 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    rw [← hM]; exact card_highRank_regime_le h hn hn' hA hB
  have b6 : #E6 * 32 ≤ Fintype.card MA * Fintype.card MB := by
    have he : #E6 = #{p : MB × MA | ∃ y ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
        hammingNorm y ≤ peWeight s ∧ peRank n < finrank F2 (colSpace y)} :=
      card_equiv (Equiv.prodComm MA MB) fun p => by
        simp only [E6, mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap,
          Prod.snd_swap]
    rw [he, ← hM]; exact card_highRank_regime_le h hn hn' hB hA
  calc #{p : MA × MB | ¬ PEPair s n p.1 p.2} * 32
      ≤ #(E1 ∪ E2 ∪ E3 ∪ E4 ∪ (E5 ∪ E6)) * 32 :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (#E1 + #E2 + #E3 + #E4 + (#E5 + #E6)) * 32 :=
        Nat.mul_le_mul_right _ (card_union6_le _ _ _ _ _ _)
    _ ≤ _ := by nlinarith

/-- **Good, product-expanding local codes**: `GoodLocalCodes`, and the codes and their duals are
`1 / (2 s²)`-product-expanding. -/
structure GoodLocalCodesPE [DecidableEq A] [DecidableEq B] (s D n : ℕ) (CA : LinearCode F2 A)
    (CB : LinearCode F2 B) : Prop extends GoodLocalCodes s D n CA CB where
  pe : IsProductExpanding CA CB (peRho s)
  pe' : IsProductExpanding CA.dual CB.dual (peRho s)

open scoped Classical in
/-- **Existence of good, product-expanding local codes** for quantum Tanner codes in the regime
`64 ≤ D`, `512 D (log₂ s + 1) ≤ s`. -/
theorem exists_good_localCodes_pe [DecidableEq A] [DecidableEq B] (h : QtRegime s D)
    (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8) (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) :
    ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B), GoodLocalCodesPE s D n CA CB := by
  set MA := Matrix (Fin (qtRows n)) A F2
  set MB := Matrix (Fin (qtRows n)) B F2
  have hgood := card_not_goodPair_regime_le h hn hn' hA hB
  have hpe := card_not_pePair_le h hn hn' hA hB
  set N := Fintype.card MA * Fintype.card MB
  have hN : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  obtain ⟨⟨G, H⟩, hGH, hP⟩ : ∃ p : MA × MB,
      GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
        ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) p.1 p.2 ∧ PEPair s n p.1 p.2 := by
    by_contra hall
    simp only [not_exists, not_and_or] at hall
    have hcov : (univ : Finset (MA × MB)) ⊆
        ({p | ¬ GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
          ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) p.1 p.2} : Finset (MA × MB)) ∪
          ({p | ¬ PEPair s n p.1 p.2} : Finset (MA × MB)) := by
      intro p _
      rcases hall p with hp | hp
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hp⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hp⟩)
    have hle := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_prod] at hle
    have hg : #{p : MA × MB | ¬ GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
        ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) p.1 p.2} * 8 ≤ 3 * N := by
      have : (#{p : MA × MB | ¬ GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
          ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) p.1 p.2} : ℝ) * 8 ≤ 3 * N := by
        push_cast [N]; linarith
      exact_mod_cast this
    obtain ⟨M, hM, hMe⟩ : ∃ M, M * 32 ≤ 6 * N ∧ #{p : MA × MB | ¬ PEPair s n p.1 p.2} = M :=
      ⟨_, hpe, by congr!⟩
    rw [hMe] at hle
    omega
  dsimp only at hGH hP
  have hs := h.s_ge
  have hs1 : 1 ≤ s := by omega
  exact ⟨_, _, { goodLocalCodes_of_goodPair h hn hB hGH with
    pe := hP.pe hs1 (h.rank_pos hn) hA hB hn'
    pe' := hP.pe' hs1 (h.rank_pos hn) hA hB hn' }⟩

end LinearCode
