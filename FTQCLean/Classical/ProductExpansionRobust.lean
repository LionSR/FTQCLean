/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProductExpansion
import FTQCLean.Classical.DualTensorCodes

/-!
# Product expansion from robustness

Robustness and product expansion are two ways of saying that a word of the dual tensor code is
close to a sum of a few lines. Robustness (Leverrier–Zémor) bounds the number of lines only for
words of weight at most `w`. Product expansion (Kalachev–Panteleev) asks for a bound for every
word. A word heavier than `w` is a sum of at most `n₂` columns and `n₁` rows, so the trivial
splitting has cost `ρ · 2 n₁ n₂ ≤ w`, which is fine when `ρ` is small enough.

This gives product expansion with a constant `ρ` that depends on the lengths. That is the
quantitative statement which the single-shot decoders need, since their local codes have fixed
length.

## Main results

* `LinearCode.colSupp_subset_of_vanish`, `LinearCode.rowSupp_subset_of_vanish`.
* `LinearCode.IsRobust.isProductExpanding`: a `w`-robust pair with line constants `d₁ d₂` and
  with distances `δ₁ δ₂` satisfying `w < d₂ δ₁` and `w < d₁ δ₂` is `ρ`-product-expanding, whenever
  `ρ (n₁ / d₁ + n₂ / d₂) ≤ 1` and `ρ · 2 n₁ n₂ ≤ w + 1`.
-/

open Finset

namespace LinearCode

variable {K ι₁ ι₂ : Type*} [Field K] [DecidableEq K] [Fintype ι₁] [Fintype ι₂]

/-- The columns of an array vanishing off `S` lie in `S`. -/
theorem colSupp_subset_of_vanish {c : ι₁ × ι₂ → K} {S : Finset ι₂}
    (h : ∀ i j, j ∉ S → c (i, j) = 0) : colSupp c ⊆ S := by
  intro j hj
  by_contra hjS
  simp only [colSupp, mem_filter, mem_univ, true_and] at hj
  exact hj (funext fun i => h i j hjS)

/-- The rows of an array vanishing off `R` lie in `R`. -/
theorem rowSupp_subset_of_vanish {r : ι₁ × ι₂ → K} {R : Finset ι₁}
    (h : ∀ i j, i ∉ R → r (i, j) = 0) : rowSupp r ⊆ R := by
  intro i hi
  by_contra hiR
  simp only [rowSupp, mem_filter, mem_univ, true_and] at hi
  exact hi (funext fun j => h i j hiR)

omit [DecidableEq K] [Fintype ι₁] [Fintype ι₂] in
/-- Every word of the dual tensor code has some splitting. -/
theorem exists_split_dualTensor {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) :
    ∃ c ∈ productCode C₁ ⊤, ∃ r ∈ productCode ⊤ C₂, x = c + r := by
  obtain ⟨c, hc, r, hr, h⟩ := Submodule.mem_sup.1 hx
  exact ⟨c, hc, r, hr, h.symm⟩

/-- **Robustness gives product expansion.** A `w`-robust pair whose distances exceed the cover
sizes is product-expanding, with a constant small enough for the trivial splitting of words
heavier than `w`. -/
theorem IsRobust.isProductExpanding {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {d₁ d₂ w δ₁ δ₂ : ℕ} (hrob : IsRobust C₁ C₂ d₁ d₂ w)
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → δ₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → δ₂ ≤ hammingNorm b)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hw₁ : w < d₂ * δ₁) (hw₂ : w < d₁ * δ₂) {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hρ₁ : ρ * (Fintype.card ι₁ / d₁ + Fintype.card ι₂ / d₂) ≤ 1)
    (hρ₂ : ρ * (2 * Fintype.card ι₁ * Fintype.card ι₂) ≤ w + 1) :
    IsProductExpanding C₁ C₂ ρ := by
  intro x hx
  set n₁ := Fintype.card ι₁
  set n₂ := Fintype.card ι₂
  by_cases hxw : hammingNorm x ≤ w
  · obtain ⟨R, S, hR, hS, hvan⟩ := hrob x hx hxw
    have hRc : R.card < δ₁ := by
      by_contra h
      have : d₂ * δ₁ ≤ R.card * d₂ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hSc : S.card < δ₂ := by
      by_contra h
      have : d₁ * δ₂ ≤ S.card * d₁ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨c, hc, r, hr, hsplit, hcS, hrR⟩ := exists_split_of_vanish
      (inf_supp_eq_bot h₁ hRc) (inf_supp_eq_bot h₂ hSc) hx hvan
    refine ⟨c, hc, r, hr, hsplit, ?_⟩
    have hcs : ((colSupp c).card : ℝ) ≤ S.card :=
      Nat.cast_le.2 (card_le_card (colSupp_subset_of_vanish hcS))
    have hrs : ((rowSupp r).card : ℝ) ≤ R.card :=
      Nat.cast_le.2 (card_le_card (rowSupp_subset_of_vanish hrR))
    have hd₁' : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
    have hd₂' : (0 : ℝ) < d₂ := by exact_mod_cast hd₂
    have hS' : (S.card : ℝ) ≤ hammingNorm x / d₁ := by
      rw [le_div_iff₀ hd₁']; exact_mod_cast hS
    have hR' : (R.card : ℝ) ≤ hammingNorm x / d₂ := by
      rw [le_div_iff₀ hd₂']; exact_mod_cast hR
    have hx0 : (0 : ℝ) ≤ hammingNorm x := Nat.cast_nonneg _
    calc ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card)
        ≤ ρ * (n₁ * (hammingNorm x / d₁) + n₂ * (hammingNorm x / d₂)) := by
          gcongr
          · exact hcs.trans hS'
          · exact hrs.trans hR'
      _ = (ρ * (n₁ / d₁ + n₂ / d₂)) * hammingNorm x := by ring
      _ ≤ 1 * hammingNorm x := mul_le_mul_of_nonneg_right hρ₁ hx0
      _ = hammingNorm x := one_mul _
  · obtain ⟨c, hc, r, hr, hsplit⟩ := exists_split_dualTensor hx
    refine ⟨c, hc, r, hr, hsplit, ?_⟩
    have hcs : ((colSupp c).card : ℝ) ≤ n₂ := by
      exact_mod_cast card_le_univ _
    have hrs : ((rowSupp r).card : ℝ) ≤ n₁ := by
      exact_mod_cast card_le_univ _
    have hxw' : (w : ℝ) + 1 ≤ hammingNorm x := by
      have : w + 1 ≤ hammingNorm x := by omega
      exact_mod_cast this
    calc ρ * (n₁ * (colSupp c).card + n₂ * (rowSupp r).card)
        ≤ ρ * (n₁ * n₂ + n₂ * n₁) := by gcongr
      _ = ρ * (2 * n₁ * n₂) := by ring
      _ ≤ w + 1 := hρ₂
      _ ≤ hammingNorm x := hxw'

end LinearCode
