/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.BinaryMacWilliams
import FTQCLean.Classical.HammingCode
import FTQCLean.Classical.Cyclic.GolayDesign

/-!
# The weight enumerator of the binary Hamming codes

Let `H` be the binary Hamming code with `r ≥ 1` checks, of length `n = 2^r - 1`. Its dual, the
simplex code, has `2^r` words, all nonzero ones of weight `2^{r-1}`. The MacWilliams identity
(`LinearCode.binaryMacWilliams`) then gives the weight enumerator of `H`
(`LinearCode.HammingWeights.weightEnumerator`):

`2^r W_H(x, y) = (x + y)^n + (2^r - 1) (x + y)^{2^{r-1} - 1} (x - y)^{2^{r-1}}`,

where `W_H(x, y) = ∑_{c ∈ H} x^{n - wt c} y^{wt c}`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 1, §5 and
  Ch. 5, §2, Problem 2.
-/

open Finset Module

namespace LinearCode.HammingWeights

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The length of the Hamming code is `2^r - 1`. -/
theorem card_index : Fintype.card {v : κ → ZMod 2 // v ≠ 0} + 1 = 2 ^ Fintype.card κ := by
  have := (isHammingMatrix_binaryHammingMatrix κ).card
  simpa [ZMod.card] using this

/-- The nonzero words of the simplex code have weight `2^{r-1}`. -/
theorem two_mul_hammingNorm_simplex {u : {v : κ → ZMod 2 // v ≠ 0} → ZMod 2}
    (hu : u ∈ (binaryHammingCode κ).dual) (hne : u ≠ 0) :
    2 * hammingNorm u = 2 ^ Fintype.card κ := by
  rw [binaryHammingCode, dual_ofCheck, mem_ofGenerator] at hu
  obtain ⟨c, rfl⟩ := hu
  have hc : c ≠ 0 := by
    rintro rfl
    exact hne (Matrix.zero_vecMul _)
  have := (isHammingMatrix_binaryHammingMatrix κ).hammingNorm_vecMul hc
  simp only [ZMod.card] at this
  omega

/-- The simplex code has `2^r` words. -/
theorem card_words_simplex : #(words (binaryHammingCode κ).dual) = 2 ^ Fintype.card κ := by
  rw [LinearCode.card_words, binaryHammingCode, dual_ofCheck, finrank_ofGenerator,
    (isHammingMatrix_binaryHammingMatrix κ).rank_eq_card]

/-- **The weight enumerator of the binary Hamming code.** -/
theorem weightEnumerator [Nonempty κ] (x y : ℂ) :
    (2 ^ Fintype.card κ : ℂ) * ∑ v ∈ words (binaryHammingCode κ),
        x ^ (Fintype.card {v : κ → ZMod 2 // v ≠ 0} - hammingNorm v) * y ^ hammingNorm v =
      (x + y) ^ Fintype.card {v : κ → ZMod 2 // v ≠ 0} +
        (2 ^ Fintype.card κ - 1) * (x + y) ^ (2 ^ (Fintype.card κ - 1) - 1) *
          (x - y) ^ 2 ^ (Fintype.card κ - 1) := by
  have hr : 0 < Fintype.card κ := Fintype.card_pos
  have hn := card_index (κ := κ)
  have h2 : 2 ^ Fintype.card κ = 2 * 2 ^ (Fintype.card κ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have h := binaryMacWilliams (binaryHammingCode κ).dual x y
  rw [dual_dual, card_words_simplex] at h
  push_cast at h
  rw [h, ← add_sum_erase _ _ (mem_words.2 (Submodule.zero_mem _))]
  simp only [hammingNorm_zero, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  have hw : ∀ u ∈ (words (binaryHammingCode κ).dual).erase 0,
      (x + y) ^ (Fintype.card {v : κ → ZMod 2 // v ≠ 0} - hammingNorm u) *
        (x - y) ^ hammingNorm u =
      (x + y) ^ (2 ^ (Fintype.card κ - 1) - 1) * (x - y) ^ 2 ^ (Fintype.card κ - 1) := by
    intro u hu
    obtain ⟨hne, hu⟩ := mem_erase.1 hu
    have := two_mul_hammingNorm_simplex (mem_words.1 hu) hne
    have hwt : hammingNorm u = 2 ^ (Fintype.card κ - 1) := by omega
    rw [hwt]
    congr 2
    omega
  rw [sum_congr rfl hw, sum_const, card_erase_of_mem (mem_words.2 (Submodule.zero_mem _)),
    card_words_simplex, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_two_pow), mul_assoc]
  push_cast
  ring

end LinearCode.HammingWeights
