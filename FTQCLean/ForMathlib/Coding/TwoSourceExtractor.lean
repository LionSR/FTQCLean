/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BLR
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Lindsey's lemma and the inner-product two-source extractor

Let `H : α → β → ℝ` have pairwise orthogonal rows of squared length `N`
(`TwoSource.RowOrth H N`), e.g. a Hadamard matrix.

* `TwoSource.abs_bilinear_le`: for all weight vectors `p, q`,
  `|∑ᵢⱼ pᵢ qⱼ Hᵢⱼ| ≤ √N ‖p‖₂ ‖q‖₂`.
* `TwoSource.lindsey` (**Lindsey's lemma**): for `A ⊆ α`, `B ⊆ β`,
  `|∑_{i ∈ A, j ∈ B} Hᵢⱼ| ≤ √(N |A| |B|)`.
* `TwoSource.had_rowOrth`: the character table `(-1)^{x ⬝ y}` of `𝔽₂ⁿ` has orthogonal rows
  with `N = 2ⁿ`.

**Theorem** (`TwoSource.inner_product_extractor`; Chor–Goldreich 1988). Let `X`, `Y` be
independent random variables on `𝔽₂ⁿ` with `Pr[X = x] ≤ δ₁` and `Pr[Y = y] ≤ δ₂` (min-entropies
`k₁ = log₂ 1/δ₁`, `k₂ = log₂ 1/δ₂`). Then the bit `⟨X, Y⟩` is close to uniform:
`|Pr[⟨X, Y⟩ = 0] - 1/2| ≤ √(2ⁿ δ₁ δ₂) / 2 = 2^{(n - k₁ - k₂)/2 - 1}`.
So the inner product is a two-source extractor as soon as `k₁ + k₂ > n`.

## References

* B. Chor, O. Goldreich, *Unbiased bits from sources of weak randomness and probabilistic
  communication complexity*, SIAM J. Comput. 17 (1988).
* N. Alon, J. Spencer, *The Probabilistic Method*, §9.1 (Lindsey's lemma).
-/

open Finset Real

namespace TwoSource

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

/-- The rows of `H` are pairwise orthogonal, each of squared length `N`. -/
def RowOrth (H : α → β → ℝ) (N : ℝ) : Prop :=
  ∀ i i', ∑ j, H i j * H i' j = if i = i' then N else 0

/-- Parseval for the row combination `∑ᵢ pᵢ Hᵢ`. -/
theorem sum_row_sq {H : α → β → ℝ} {N : ℝ} (hH : RowOrth H N) (p : α → ℝ) :
    ∑ j, (∑ i, p i * H i j) ^ 2 = N * ∑ i, p i ^ 2 := by
  unfold RowOrth at hH
  calc ∑ j, (∑ i, p i * H i j) ^ 2
        = ∑ j, ∑ i, ∑ i', p i * p i' * (H i j * H i' j) :=
        sum_congr rfl fun j _ => by
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
    _ = ∑ i, ∑ i', p i * p i' * ∑ j, H i j * H i' j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i' _ => by rw [mul_sum]
    _ = ∑ i, p i * p i * N := by
        simp only [hH, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    _ = N * ∑ i, p i ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- **Weighted Lindsey lemma**: `|pᵀ H q| ≤ √N ‖p‖ ‖q‖`. -/
theorem abs_bilinear_le {H : α → β → ℝ} {N : ℝ} (hH : RowOrth H N) (hN : 0 ≤ N)
    (p : α → ℝ) (q : β → ℝ) :
    |∑ i, ∑ j, p i * q j * H i j| ≤ √N * √(∑ i, p i ^ 2) * √(∑ j, q j ^ 2) := by
  have e : ∑ i, ∑ j, p i * q j * H i j = ∑ j, q j * ∑ i, p i * H i j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr : √(∑ j, (∑ i, p i * H i j) ^ 2) = √N * √(∑ i, p i ^ 2) := by
    rw [sum_row_sq hH, sqrt_mul hN]
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ q (fun j => ∑ i, p i * H i j)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun j => -q j) (fun j => ∑ i, p i * H i j)
  simp only [neg_mul, sum_neg_distrib, neg_sq] at h2
  rw [hr] at h1 h2
  rw [e, abs_le]
  constructor <;> linarith

omit [DecidableEq α] in
theorem sum_ind_sq [DecidableEq α] (A : Finset α) :
    ∑ i, (if i ∈ A then (1 : ℝ) else 0) ^ 2 = #A := by
  simp

omit [Fintype α] in
/-- **Lindsey's lemma**: `|∑_{i ∈ A, j ∈ B} Hᵢⱼ| ≤ √(N |A| |B|)`. -/
theorem lindsey [Finite α] {H : α → β → ℝ} {N : ℝ} (hH : RowOrth H N) (hN : 0 ≤ N)
    (A : Finset α) (B : Finset β) :
    |∑ i ∈ A, ∑ j ∈ B, H i j| ≤ √(N * #A * #B) := by
  classical
  have := Fintype.ofFinite α
  have h := abs_bilinear_le hH hN (fun i => if i ∈ A then 1 else 0)
    (fun j => if j ∈ B then 1 else 0)
  have h1 : ∀ i, ∑ j, (if i ∈ A then (1 : ℝ) else 0) * (if j ∈ B then 1 else 0) * H i j =
      if i ∈ A then ∑ j ∈ B, H i j else 0 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, one_mul, ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    · simp [hi]
  rw [sum_congr rfl fun i _ => h1 i, sum_ite_mem, univ_inter, sum_ind_sq, sum_ind_sq] at h
  rw [sqrt_mul (by positivity), sqrt_mul hN]
  exact h

section Hadamard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character table `(-1)^{x ⬝ y}` of `𝔽₂ⁿ`. -/
def had (x y : ι → F2) : ℝ := BLR.sigma (x ⬝ᵥ y)

theorem had_rowOrth : RowOrth (had (ι := ι)) (Fintype.card (ι → F2)) := by
  intro x x'
  have h : ∀ y, had x y * had x' y = ((BLR.sigma (y ⬝ᵥ (x + x')) : ℤ) : ℝ) := by
    intro y
    simp only [had]
    rw [← Int.cast_mul, ← BLR.sigma_add, ← add_dotProduct, dotProduct_comm]
  simp only [h]
  rw [← Int.cast_sum, BLR.sum_sigma_add]
  split_ifs <;> simp

theorem card_F2 : (Fintype.card (ι → F2) : ℝ) = 2 ^ Fintype.card ι := by
  simp [ZMod.card]

/-- A distribution with all point masses at most `δ` has collision probability at most `δ`. -/
theorem sum_sq_le {γ : Type*} [Fintype γ] (p : γ → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {δ : ℝ} (hδ : ∀ x, p x ≤ δ) : ∑ x, p x ^ 2 ≤ δ := by
  calc ∑ x, p x ^ 2 ≤ ∑ x, p x * δ :=
        sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hδ x) (hp x)
    _ = δ := by rw [← sum_mul, hp1, one_mul]

/-- **Bias of the inner product** of two independent weak sources:
`|E (-1)^{⟨X,Y⟩}| ≤ √(2ⁿ δ₁ δ₂)`. -/
theorem bias_le (p q : (ι → F2) → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1) {δ₁ δ₂ : ℝ}
    (hδ₁ : ∀ x, p x ≤ δ₁) (hδ₂ : ∀ y, q y ≤ δ₂) :
    |∑ x, ∑ y, p x * q y * had x y| ≤ √(2 ^ Fintype.card ι * δ₁ * δ₂) := by
  have h := abs_bilinear_le had_rowOrth (Nat.cast_nonneg _) p q
  rw [card_F2] at h
  refine h.trans ?_
  rw [sqrt_mul' _ ((sum_sq_le q hq hq1 hδ₂).trans' (by positivity)),
    sqrt_mul (by positivity)]
  have hp2 := sqrt_le_sqrt (sum_sq_le p hp hp1 hδ₁)
  have hq2 := sqrt_le_sqrt (sum_sq_le q hq hq1 hδ₂)
  have h0 : 0 ≤ √((2 : ℝ) ^ Fintype.card ι) := sqrt_nonneg _
  have h1 : 0 ≤ √(∑ x, p x ^ 2) := sqrt_nonneg _
  have h2 : 0 ≤ √δ₁ := sqrt_nonneg _
  calc √((2 : ℝ) ^ Fintype.card ι) * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)
      ≤ √((2 : ℝ) ^ Fintype.card ι) * √δ₁ * √(∑ y, q y ^ 2) := by gcongr
    _ ≤ √((2 : ℝ) ^ Fintype.card ι) * √δ₁ * √δ₂ := by gcongr

/-- **Chor–Goldreich two-source extractor**: for independent sources with point masses at most
`δ₁` and `δ₂`, the inner-product bit is `√(2ⁿ δ₁ δ₂)/2`-close to uniform. -/
theorem inner_product_extractor (p q : (ι → F2) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ y, 0 ≤ q y) (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1) {δ₁ δ₂ : ℝ}
    (hδ₁ : ∀ x, p x ≤ δ₁) (hδ₂ : ∀ y, q y ≤ δ₂) :
    |∑ x, ∑ y, p x * q y * (if x ⬝ᵥ y = 0 then 1 else 0) - 1 / 2| ≤
      √(2 ^ Fintype.card ι * δ₁ * δ₂) / 2 := by
  have hb := bias_le p q hp hq hp1 hq1 hδ₁ hδ₂
  have hind : ∀ u : F2, (if u = 0 then (1 : ℝ) else 0) = (1 + (BLR.sigma u : ℝ)) / 2 := by
    intro u; unfold BLR.sigma; split_ifs <;> norm_num
  have hpq : ∑ x, ∑ y, p x * q y = 1 := by
    simp only [← mul_sum, hq1, mul_one, hp1]
  have e : ∑ x, ∑ y, p x * q y * (if x ⬝ᵥ y = 0 then 1 else 0) =
      (1 + ∑ x, ∑ y, p x * q y * had x y) / 2 := by
    simp only [hind]
    calc ∑ x, ∑ y, p x * q y * ((1 + (BLR.sigma (x ⬝ᵥ y) : ℝ)) / 2)
        = (∑ x, ∑ y, p x * q y + ∑ x, ∑ y, p x * q y * had x y) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun y _ => ?_
          rw [had]; ring
      _ = _ := by rw [hpq]
  rw [e, abs_le] at *
  constructor <;> linarith [hb.1, hb.2]

end Hadamard

end TwoSource
