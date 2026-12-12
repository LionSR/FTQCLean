/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLReduced

/-!
# LLL-reduced bases are nearly orthogonal

With `b*ᵢ` the Gram–Schmidt vectors and `μᵢⱼ` the Gram–Schmidt coefficients of `b`:

* `norm_sq_eq` : `‖bᵢ‖² = ‖b*ᵢ‖² + ∑_{j<i} μᵢⱼ² ‖b*ⱼ‖²` (so `‖b*ᵢ‖ ≤ ‖bᵢ‖`);
* `norm_gs_sq_le_pow'` : the Lovász chain `‖b*ⱼ‖² ≤ α^{i-j} ‖b*ᵢ‖²` for `j ≤ i < n`;
* `norm_sq_le_pow_self`, `norm_sq_le_pow` : for an LLL-reduced basis (`|μᵢⱼ| ≤ 1/2`, Lovász
  condition with `1/4 < δ ≤ 1`, `α = 1/(δ - 1/4)`), `‖bⱼ‖² ≤ αⁱ ‖b*ᵢ‖²` for `j ≤ i < n`;
* `prod_norm_sq_le` : `∏ᵢ ‖bᵢ‖² ≤ α^{n(n-1)/2} ∏ᵢ ‖b*ᵢ‖²`, the orthogonality defect bound
  (the right side is `α^{n(n-1)/2} det(L)²`).
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- `bᵢ = b*ᵢ + ∑_{j<i} μᵢⱼ b*ⱼ`. -/
theorem b_eq (i : ℕ) : b i = gs b i + ∑ j ∈ Iio i, μ b i j • gs b j := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [μ, real_inner_comm]
  simp

/-- `‖bᵢ‖² = ‖b*ᵢ‖² + ∑_{j<i} μᵢⱼ² ‖b*ⱼ‖²`. -/
theorem norm_sq_eq (i : ℕ) :
    ‖b i‖ ^ 2 = ‖gs b i‖ ^ 2 + ∑ j ∈ Iio i, μ b i j ^ 2 * ‖gs b j‖ ^ 2 := by
  have horth : ∀ j k, j ≠ k → ⟪gs b j, gs b k⟫ = 0 := fun j k h => gramSchmidt_orthogonal ℝ b h
  rw [← real_inner_self_eq_norm_sq, b_eq b i]
  simp only [inner_add_left, inner_add_right, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  have h2 : ∑ j ∈ Iio i, μ b i j * ⟪gs b j, gs b i⟫ = 0 :=
    sum_eq_zero fun j hj => by rw [horth j i (ne_of_lt (mem_Iio.1 hj)), mul_zero]
  have h3 : ∑ j ∈ Iio i, μ b i j *
      (⟪gs b i, gs b j⟫ + ∑ k ∈ Iio i, μ b i k * ⟪gs b k, gs b j⟫) =
      ∑ j ∈ Iio i, μ b i j ^ 2 * ‖gs b j‖ ^ 2 := by
    refine sum_congr rfl fun j hj => ?_
    rw [horth i j (ne_of_gt (mem_Iio.1 hj)), zero_add, sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq]; ring
    · intro k _ hkj; rw [horth k j hkj, mul_zero]
    · intro h; exact absurd hj h
  rw [h2, h3, real_inner_self_eq_norm_sq]
  ring

/-- The Gram–Schmidt vectors are no longer than the basis vectors. -/
theorem norm_gs_le_norm (i : ℕ) : ‖gs b i‖ ≤ ‖b i‖ := by
  have h := norm_sq_eq b i
  have : 0 ≤ ∑ j ∈ Iio i, μ b i j ^ 2 * ‖gs b j‖ ^ 2 := sum_nonneg fun j _ => by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The Lovász chain: `‖b*ⱼ‖² ≤ α^{i-j} ‖b*ᵢ‖²` for `j ≤ i < n`. -/
theorem norm_gs_sq_le_pow' {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ)
    (hsize : ∀ i, i + 1 < n → |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2)
    {j : ℕ} : ∀ d, j + d < n → ‖gs b j‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ d * ‖gs b (j + d)‖ ^ 2 := by
  have hd : 0 < δ - 1 / 4 := by linarith
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hjd
    have h := lovasz_step b (hsize (j + d) (by omega)) (hlov (j + d) (by omega))
    have ih' := ih (by omega)
    have : ‖gs b (j + d)‖ ^ 2 ≤ 1 / (δ - 1 / 4) * ‖gs b (j + d + 1)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]; linarith
    calc ‖gs b j‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ d * ‖gs b (j + d)‖ ^ 2 := ih'
      _ ≤ (1 / (δ - 1 / 4)) ^ d * (1 / (δ - 1 / 4) * ‖gs b (j + d + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [← add_assoc]; ring

/-- `1 + (1/4) ∑_{m=1}^{i} αᵐ ≤ αⁱ` for `α ≥ 4/3`. -/
theorem one_add_quarter_geom_le {α : ℝ} (hα : 4 / 3 ≤ α) (i : ℕ) :
    1 + 1 / 4 * ∑ m ∈ range i, α ^ (m + 1) ≤ α ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    have hpos : 0 ≤ α ^ i := pow_nonneg (by linarith) i
    nlinarith

/-- For an LLL-reduced basis, `‖bᵢ‖² ≤ αⁱ ‖b*ᵢ‖²`. -/
theorem norm_sq_le_pow_self {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hsize : ∀ i j, j < i → i < n → |μ b i j| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2)
    {i : ℕ} (hi : i < n) : ‖b i‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ i * ‖gs b i‖ ^ 2 := by
  set α := 1 / (δ - 1 / 4)
  have hd : 0 < δ - 1 / 4 := by linarith
  have hα : 4 / 3 ≤ α := by
    simp only [α]; rw [le_div_iff₀ hd]; linarith
  have hsize' : ∀ k, k + 1 < n → |μ b (k + 1) k| ≤ 1 / 2 :=
    fun k hk => hsize (k + 1) k (by omega) hk
  rw [norm_sq_eq b i]
  have hterm : ∀ j ∈ Iio i, μ b i j ^ 2 * ‖gs b j‖ ^ 2 ≤
      1 / 4 * (α ^ (i - j) * ‖gs b i‖ ^ 2) := by
    intro j hj
    have hji := mem_Iio.1 hj
    have hμ : μ b i j ^ 2 ≤ 1 / 4 := by
      have h := hsize i j hji hi
      have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      linarith
    have hchain := norm_gs_sq_le_pow' b hδ hsize' hlov (j := j) (i - j) (by omega)
    rw [show j + (i - j) = i by omega] at hchain
    exact mul_le_mul hμ hchain (sq_nonneg _) (by norm_num)
  have hsum := sum_le_sum hterm
  rw [← mul_sum, ← sum_mul] at hsum
  have hre : ∑ j ∈ Iio i, α ^ (i - j) = ∑ m ∈ range i, α ^ (m + 1) := by
    rw [show Iio i = range i by ext; simp, ← sum_range_reflect]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    congr 1
    omega
  rw [hre] at hsum
  have hgeom := one_add_quarter_geom_le hα i
  have hg0 : 0 ≤ ‖gs b i‖ ^ 2 := sq_nonneg _
  nlinarith

/-- For an LLL-reduced basis, `‖bⱼ‖² ≤ αⁱ ‖b*ᵢ‖²` whenever `j ≤ i < n`. -/
theorem norm_sq_le_pow {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hsize : ∀ i j, j < i → i < n → |μ b i j| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2)
    {i j : ℕ} (hji : j ≤ i) (hi : i < n) :
    ‖b j‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ i * ‖gs b i‖ ^ 2 := by
  have hd : 0 < δ - 1 / 4 := by linarith
  have h1 := norm_sq_le_pow_self b hδ hδ1 hsize hlov (hji.trans_lt hi)
  have hsize' : ∀ k, k + 1 < n → |μ b (k + 1) k| ≤ 1 / 2 :=
    fun k hk => hsize (k + 1) k (by omega) hk
  have h2 := norm_gs_sq_le_pow' b hδ hsize' hlov (j := j) (i - j) (by omega)
  rw [show j + (i - j) = i by omega] at h2
  calc ‖b j‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ j * ‖gs b j‖ ^ 2 := h1
    _ ≤ (1 / (δ - 1 / 4)) ^ j * ((1 / (δ - 1 / 4)) ^ (i - j) * ‖gs b i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (δ - 1 / 4)) ^ i * ‖gs b i‖ ^ 2 := by
        rw [← mul_assoc, ← pow_add, show j + (i - j) = i by omega]

/-- **Orthogonality defect of an LLL-reduced basis**:
`∏ᵢ ‖bᵢ‖² ≤ α^{n(n-1)/2} ∏ᵢ ‖b*ᵢ‖²`. -/
theorem prod_norm_sq_le {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hsize : ∀ i j, j < i → i < n → |μ b i j| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2) :
    ∏ i ∈ range n, ‖b i‖ ^ 2 ≤
      (1 / (δ - 1 / 4)) ^ (n * (n - 1) / 2) * ∏ i ∈ range n, ‖gs b i‖ ^ 2 := by
  have hd : 0 < δ - 1 / 4 := by linarith
  calc ∏ i ∈ range n, ‖b i‖ ^ 2
      ≤ ∏ i ∈ range n, ((1 / (δ - 1 / 4)) ^ i * ‖gs b i‖ ^ 2) :=
        prod_le_prod₀ (fun i _ => sq_nonneg _)
          fun i hi => norm_sq_le_pow_self b hδ hδ1 hsize hlov (mem_range.1 hi)
    _ = (1 / (δ - 1 / 4)) ^ (∑ i ∈ range n, i) * ∏ i ∈ range n, ‖gs b i‖ ^ 2 := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    _ = _ := by rw [sum_range_id]

end LLLReduction
