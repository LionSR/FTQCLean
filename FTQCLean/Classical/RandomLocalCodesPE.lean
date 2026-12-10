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
length `n = s⁸`, `k = s⁸ / 4` rows, over `𝔽₂`. There, the random local codes
`C_A = ofGenerator G` and `C_B = ofCheck H` are `ρ`-product-expanding with `ρ = 1 / (2 s²)`,
and so are their duals `ofCheck G` and `ofGenerator H`. This holds for all pairs `(G, H)` except
a small fraction. The decoders need `ρ s⁴` large (`hbig`), so the length-dependent `ρ` is
enough.

The proof follows Kalachev–Panteleev, *Two-sided robustly testable codes*, Theorem 1, with the
probabilistic Lemma 4 repaired (`FTQCLean.Classical.RandomProductExpansion`). The four codes are
`(2 s⁷, k / 2)`-sparse-generic, and no dual tensor word of weight at most `s¹⁴` has rank above
`k / 2` (`LinearCode.PEPair`). Then the deterministic theorem
`LinearCode.isProductExpanding_of_sparseGeneric` applies with `b = s⁷` and `w = s¹⁴`.

## Main results

* `LinearCode.PEPair`, `LinearCode.PEPair.pe`, `LinearCode.PEPair.pe'`.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

universe u

/-- The sparsity scale `a = 2 s⁷`. -/
def peSparse (s : ℕ) : ℕ := 2 * s ^ 7

/-- The rank threshold `t = k / 2`. -/
def peRank (s : ℕ) : ℕ := qtRows s / 2

/-- The weight threshold `w = s¹⁴`. -/
def peWeight (s : ℕ) : ℕ := s ^ 14

/-- The product-expansion constant `ρ = 1 / (2 s²)`. -/
noncomputable def peRho (s : ℕ) : ℝ := 1 / (2 * (s : ℝ) ^ 2)

variable {A B : Type u} [Fintype A] [Fintype B]

/-- **Product expansion at length `s⁸`.** Two `(2 s⁷, t)`-sparse-generic codes of length `s⁸`,
with `t ≥ 1` and no dual tensor word of weight at most `s¹⁴` of column rank above `t`, are
`1 / (2 s²)`-product-expanding. -/
theorem isProductExpanding_peRho {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {C₁ : LinearCode F2 A}
    {C₂ : LinearCode F2 B} (hA : Fintype.card A = s ^ 8) (hB : Fintype.card B = s ^ 8)
    (h₁ : IsSparseGeneric C₁ (peSparse s) t) (h₂ : IsSparseGeneric C₂ (peSparse s) t)
    (hrank : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ peWeight s →
      finrank F2 (colSpace x) ≤ t) :
    IsProductExpanding C₁ C₂ (peRho s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  refine isProductExpanding_of_sparseGeneric (b := s ^ 7) (w := s ^ 14) h₁ h₂ ht le_rfl ?_
    (fun x hx hw => ⟨hrank x hx hw, by rw [finrank_rowSpace]; exact hrank x hx hw⟩)
    (by unfold peRho; positivity) ?_ ?_
  · have : s ^ 14 = s ^ 7 * s ^ 7 := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · rw [hA, hB, peRho]
    push_cast
    have h2 : (2 : ℝ) * s ^ 2 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : ((s : ℝ) ^ 8 + s ^ 8) = 2 * s ^ 2 * s ^ 6 := by ring
    rw [this]
    have h6 : (s : ℝ) ^ 6 ≤ s ^ 7 := pow_le_pow_right₀ (by exact_mod_cast hs) (by norm_num)
    nlinarith [sq_nonneg (s : ℝ), pow_pos hs0 2]
  · rw [hA, hB, peRho]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * s ^ 8 * s ^ 8 = 2 * s ^ 2 * s ^ 14 := by ring
    rw [this]
    nlinarith [pow_pos hs0 2, pow_pos hs0 14]

/-- **Product-expanding random pairs.** The four local codes are sparse-generic, and no light
word of either dual tensor code has high rank. -/
structure PEPair (s : ℕ) (G : Matrix (Fin (qtRows s)) A F2) (H : Matrix (Fin (qtRows s)) B F2) :
    Prop where
  genG : IsSparseGeneric (ofGenerator G) (peSparse s) (peRank s)
  chkH : IsSparseGeneric (ofCheck H) (peSparse s) (peRank s)
  chkG : IsSparseGeneric (ofCheck G) (peSparse s) (peRank s)
  genH : IsSparseGeneric (ofGenerator H) (peSparse s) (peRank s)
  rank : ∀ x ∈ dualTensor (ofGenerator G) (ofCheck H), hammingNorm x ≤ peWeight s →
    finrank F2 (colSpace x) ≤ peRank s
  rank' : ∀ y ∈ dualTensor (ofGenerator H) (ofCheck G), hammingNorm y ≤ peWeight s →
    finrank F2 (colSpace y) ≤ peRank s

namespace PEPair

variable {s : ℕ} {G : Matrix (Fin (qtRows s)) A F2} {H : Matrix (Fin (qtRows s)) B F2}

/-- `C_A = ofGenerator G` and `C_B = ofCheck H` are product-expanding. -/
theorem pe (h : PEPair s G H) (hs : 1 ≤ s) (ht : 1 ≤ peRank s) (hA : Fintype.card A = s ^ 8)
    (hB : Fintype.card B = s ^ 8) :
    IsProductExpanding (ofGenerator G) (ofCheck H) (peRho s) :=
  isProductExpanding_peRho hs ht hA hB h.genG h.chkH h.rank

/-- The duals `C_A^⊥ = ofCheck G` and `C_B^⊥ = ofGenerator H` are product-expanding. -/
theorem pe' (h : PEPair s G H) (hs : 1 ≤ s) (ht : 1 ≤ peRank s) (hA : Fintype.card A = s ^ 8)
    (hB : Fintype.card B = s ^ 8) :
    IsProductExpanding (ofGenerator G).dual (ofCheck H).dual (peRho s) := by
  rw [dual_ofGenerator, dual_ofCheck]
  exact (isProductExpanding_peRho hs ht hB hA h.genH h.chkG h.rank').symm

end PEPair

end LinearCode
