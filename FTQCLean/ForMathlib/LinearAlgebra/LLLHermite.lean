/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GramDeterminant

/-!
# The Hermite-type bound for LLL-reduced bases

For an LLL-reduced basis `b₀, …, b_{n-1}` (consecutive size reduction and the Lovász condition
with `1/4 < δ`, `α = 1/(δ - 1/4)`):

* `pow_norm_sq_le_D` : `‖b₀‖^{2n} ≤ α^{n(n-1)/2} D_n`;
* `pow_norm_sq_le_det_gram` : `‖b₀‖^{2n} ≤ α^{n(n-1)/2} det ⟪bᵢ, bⱼ⟫`, i.e.
  `‖b₀‖ ≤ α^{(n-1)/4} det(L)^{1/n}` — for `δ = 3/4`, `‖b₀‖ ≤ 2^{(n-1)/4} det(L)^{1/n}`.
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- `‖b₀‖^{2n} ≤ α^{n(n-1)/2} D_n`. -/
theorem pow_norm_sq_le_D {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ)
    (hsize : ∀ i, i + 1 < n → |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2) :
    (‖b 0‖ ^ 2) ^ n ≤ (1 / (δ - 1 / 4)) ^ (n * (n - 1) / 2) * D b n := by
  have hd : 0 < δ - 1 / 4 := by linarith
  have h := norm_gs_sq_le_pow b hδ hsize hlov
  calc (‖b 0‖ ^ 2) ^ n = ∏ _k ∈ range n, ‖b 0‖ ^ 2 := by rw [prod_const, card_range]
    _ ≤ ∏ k ∈ range n, ((1 / (δ - 1 / 4)) ^ k * ‖gs b k‖ ^ 2) :=
        prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k hk => h k (mem_range.1 hk)
    _ = (1 / (δ - 1 / 4)) ^ (∑ k ∈ range n, k) * D b n := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, D]
    _ = _ := by rw [sum_range_id]

/-- **Hermite-type bound**: `‖b₀‖^{2n} ≤ α^{n(n-1)/2} det ⟪bᵢ, bⱼ⟫`. -/
theorem pow_norm_sq_le_det_gram {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ)
    (hsize : ∀ i, i + 1 < n → |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2) :
    (‖b 0‖ ^ 2) ^ n ≤ (1 / (δ - 1 / 4)) ^ (n * (n - 1) / 2) * (gram b n).det := by
  rw [det_gram]
  exact pow_norm_sq_le_D b hδ hsize hlov

end LLLReduction
