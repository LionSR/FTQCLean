/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GramSchmidtUnique
import FTQCLean.ForMathlib.LinearAlgebra.LLLBasis

/-!
# The swap step of the LLL algorithm

Swapping `b_k` and `b_{k+1}` changes only two Gram–Schmidt vectors. With
`μ = μ_{k+1,k}`, `u = b*_{k+1} + μ b*_k` and `w = b*_k - (⟪b*_k, u⟫ / ‖u‖²) u`:

* `gs_swap` : the Gram–Schmidt vectors of the swapped basis are `b*ᵢ` for `i ∉ {k, k+1}`,
  `u` at `k` and `w` at `k + 1`;
* `norm_u_sq` : `‖u‖² = ‖b*_{k+1}‖² + μ² ‖b*_k‖²`, so if the Lovász condition fails at `k`
  then `‖u‖² < δ ‖b*_k‖²`;
* `norm_u_sq_mul_norm_w_sq` : `‖u‖² ‖w‖² = ‖b*_k‖² ‖b*_{k+1}‖²` (the area of the swapped pair
  is preserved).

Hence the LLL potential `∏ᵢ ∏_{j<i} ‖b*ⱼ‖²` drops by a factor `δ` at each swap.
-/

open InnerProductSpace Finset RealInnerProductSpace Submodule

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E) (k : ℕ)

/-- The new `k`-th Gram–Schmidt vector `u = b*_{k+1} + μ_{k+1,k} b*_k`. -/
noncomputable def u : E := gs b (k + 1) + μ b (k + 1) k • gs b k

/-- The coefficient `ν = ⟪b*_k, u⟫ / ‖u‖²`. -/
noncomputable def ν : ℝ := ⟪gs b k, u b k⟫ / ‖u b k‖ ^ 2

/-- The new `(k+1)`-th Gram–Schmidt vector `w = b*_k - ν u`. -/
noncomputable def w : E := gs b k - ν b k • u b k

/-- The candidate Gram–Schmidt family of the swapped basis. -/
noncomputable def g : ℕ → E := fun i =>
  if i = k then u b k else if i = k + 1 then w b k else gs b i

/-- The swapped basis. -/
def swapAt : ℕ → E := fun i => b (Equiv.swap k (k + 1) i)

/-- Gram–Schmidt vectors are pairwise orthogonal. -/
theorem gs_orth {i j : ℕ} (h : i ≠ j) : ⟪gs b i, gs b j⟫ = 0 := gramSchmidt_orthogonal ℝ b h

/-- `u ⊥ b*ᵢ` for `i ∉ {k, k+1}`. -/
theorem inner_gs_u {i : ℕ} (hk : i ≠ k) (hk1 : i ≠ k + 1) : ⟪gs b i, u b k⟫ = 0 := by
  rw [u, inner_add_right, inner_smul_right, gs_orth b hk1, gs_orth b hk, mul_zero, add_zero]

/-- `w ⊥ b*ᵢ` for `i ∉ {k, k+1}`. -/
theorem inner_gs_w {i : ℕ} (hk : i ≠ k) (hk1 : i ≠ k + 1) : ⟪gs b i, w b k⟫ = 0 := by
  rw [w, inner_sub_right, inner_smul_right, inner_gs_u b k hk hk1, gs_orth b hk, mul_zero,
    sub_zero]

/-- `u ⊥ w`. -/
theorem inner_u_w : ⟪u b k, w b k⟫ = 0 := by
  rw [w, inner_sub_right, inner_smul_right, ν, real_inner_comm (u b k) (gs b k)]
  by_cases h0 : u b k = 0
  · simp [h0]
  · rw [real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), sub_self]

/-- The candidate family is pairwise orthogonal. -/
theorem g_orth : ∀ i j, i ≠ j → ⟪g b k i, g b k j⟫ = 0 := by
  intro i j hij
  simp only [g]
  by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hi1 : i = k + 1 <;>
    by_cases hj1 : j = k + 1 <;>
    simp only [hi, hj, hi1, hj1, ite_true, ite_false, Nat.succ_ne_self] <;>
    first
    | omega
    | exact inner_u_w b k
    | (rw [real_inner_comm]; exact inner_u_w b k)
    | (rw [real_inner_comm]; exact inner_gs_u b k (by omega) (by omega))
    | exact inner_gs_u b k (by omega) (by omega)
    | (rw [real_inner_comm]; exact inner_gs_w b k (by omega) (by omega))
    | exact inner_gs_w b k (by omega) (by omega)
    | exact gs_orth b hij

/-- The candidate family agrees with `b*` off `{k, k+1}`. -/
theorem g_of_ne {i : ℕ} (hk : i ≠ k) (hk1 : i ≠ k + 1) : g b k i = gs b i := by
  simp [g, hk, hk1]

/-- Below `k` the candidate family is `b*`. -/
theorem image_g_of_le {n : ℕ} (hn : n ≤ k) : g b k '' Set.Iio n = gs b '' Set.Iio n :=
  Set.image_congr fun i hi => g_of_ne b k (by simp at hi; omega) (by simp at hi; omega)

/-- `b*_k = w + ν u`. -/
theorem gs_k_eq : gs b k = g b k (k + 1) + ν b k • g b k k := by
  simp [g, w]

/-- `b*_{k+1}` in terms of `u, w`. -/
theorem gs_k1_eq : gs b (k + 1) = g b k k - μ b (k + 1) k • (g b k (k + 1) + ν b k • g b k k) := by
  rw [← gs_k_eq]; simp [g, u]

/-- Beyond `k + 1` the spans agree. -/
theorem span_gs_le {n : ℕ} (hn : k + 2 ≤ n) :
    span ℝ (gs b '' Set.Iio n) ≤ span ℝ (g b k '' Set.Iio n) := by
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i < n := hi
  have hk : g b k k ∈ span ℝ (g b k '' Set.Iio n) := subset_span ⟨k, by simp; omega, rfl⟩
  have hk1 : g b k (k + 1) ∈ span ℝ (g b k '' Set.Iio n) :=
    subset_span ⟨k + 1, by simp; omega, rfl⟩
  by_cases h1 : i = k
  · subst h1; rw [gs_k_eq]; exact add_mem hk1 (smul_mem _ _ hk)
  · by_cases h2 : i = k + 1
    · subst h2; rw [gs_k1_eq]
      exact sub_mem hk (smul_mem _ _ (add_mem hk1 (smul_mem _ _ hk)))
    · rw [← g_of_ne b k h1 h2]; exact subset_span ⟨i, hi, rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The swap fixes indices other than `k, k + 1`. -/
theorem swapAt_of_ne {i : ℕ} (hk : i ≠ k) (hk1 : i ≠ k + 1) : swapAt b k i = b i := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne hk hk1]

/-- The defining property of Gram–Schmidt for the candidate family. -/
theorem mem_span_swap (n : ℕ) : swapAt b k n - g b k n ∈ span ℝ (g b k '' Set.Iio n) := by
  rcases lt_trichotomy n k with hn | hn | hn
  · rw [swapAt_of_ne b k (by omega) (by omega), g_of_ne b k (by omega) (by omega),
      image_g_of_le b k hn.le]
    exact sub_gs_mem_span b n
  · subst hn
    have hsw : swapAt b n n = b (n + 1) := by simp [swapAt]
    have hgk : g b n n = u b n := by simp [g]
    rw [hsw, hgk, image_g_of_le b n le_rfl]
    have hb := b_eq b (n + 1)
    rw [show (Iio (n + 1) : Finset ℕ) = insert n (Iio n) by ext; simp,
      sum_insert (by simp)] at hb
    have : b (n + 1) - u b n = ∑ j ∈ Iio n, μ b (n + 1) j • gs b j := by
      rw [hb, u]; abel
    rw [this]
    exact sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j, mem_Iio.1 hj, rfl⟩)
  · rcases (show n = k + 1 ∨ k + 2 ≤ n by omega) with h | h
    · subst h
      have hsw : swapAt b k (k + 1) = b k := by simp [swapAt]
      have hgk : g b k (k + 1) = w b k := by simp [g]
      rw [hsw, hgk]
      have : b k - w b k = (b k - gs b k) + ν b k • g b k k := by
        simp only [w, g, ite_true]; abel
      rw [this]
      refine add_mem ?_ (smul_mem _ _ (subset_span ⟨k, by simp, rfl⟩))
      have h1 := sub_gs_mem_span b k
      rw [← image_g_of_le b k le_rfl] at h1
      exact span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))) h1
    · rw [swapAt_of_ne b k (by omega) (by omega), g_of_ne b k (by omega) (by omega)]
      exact span_gs_le b k h (sub_gs_mem_span b n)

/-- **The Gram–Schmidt vectors of the swapped basis.** -/
theorem gs_swap : gs (swapAt b k) = g b k :=
  gramSchmidt_eq_of (g_orth b k) (mem_span_swap b k)

/-- `‖u‖² = ‖b*_{k+1}‖² + μ² ‖b*_k‖²`. -/
theorem norm_u_sq : ‖u b k‖ ^ 2 = ‖gs b (k + 1)‖ ^ 2 + μ b (k + 1) k ^ 2 * ‖gs b k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, u]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, gs_orth b (Nat.succ_ne_self k), gs_orth b (Nat.succ_ne_self k).symm,
    real_inner_self_eq_norm_sq]
  ring

/-- If the Lovász condition fails at `k`, the new `‖b*_k‖²` is less than `δ ‖b*_k‖²`. -/
theorem norm_u_sq_lt {δ : ℝ}
    (hfail : ‖gs b (k + 1)‖ ^ 2 + μ b (k + 1) k ^ 2 * ‖gs b k‖ ^ 2 < δ * ‖gs b k‖ ^ 2) :
    ‖u b k‖ ^ 2 < δ * ‖gs b k‖ ^ 2 := by
  rw [norm_u_sq]; exact hfail

/-- `⟪b*_k, u⟫ = μ ‖b*_k‖²`. -/
theorem inner_gs_k_u : ⟪gs b k, u b k⟫ = μ b (k + 1) k * ‖gs b k‖ ^ 2 := by
  rw [u, inner_add_right, inner_smul_right, gs_orth b (Nat.succ_ne_self k).symm,
    real_inner_self_eq_norm_sq, zero_add]

/-- **The swap preserves the area of the pair**: `‖u‖² ‖w‖² = ‖b*_k‖² ‖b*_{k+1}‖²`. -/
theorem norm_u_sq_mul_norm_w_sq :
    ‖u b k‖ ^ 2 * ‖w b k‖ ^ 2 = ‖gs b k‖ ^ 2 * ‖gs b (k + 1)‖ ^ 2 := by
  have hw : ‖w b k‖ ^ 2 = ‖gs b k‖ ^ 2 - ν b k * ⟪gs b k, u b k⟫ := by
    have e1 : ⟪w b k, u b k⟫ = 0 := by rw [real_inner_comm]; exact inner_u_w b k
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [w]
    rw [inner_sub_right, inner_smul_right, e1, mul_zero, sub_zero, w, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      real_inner_comm (gs b k) (u b k)]
  by_cases h0 : u b k = 0
  · have hu := norm_u_sq b k
    rw [h0, norm_zero] at hu
    have h1 : ‖gs b (k + 1)‖ ^ 2 = 0 := by
      have := sq_nonneg ‖gs b (k + 1)‖
      have := mul_nonneg (sq_nonneg (μ b (k + 1) k)) (sq_nonneg ‖gs b k‖)
      nlinarith
    rw [h0, norm_zero, h1]; ring
  · have hpos : 0 < ‖u b k‖ ^ 2 := by positivity
    rw [hw, ν, inner_gs_k_u, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', norm_u_sq]
    ring

end LLLReduction
