/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# LLL-reduced bases approximate the shortest lattice vector

Let `b₀, …, b_{n-1}` be vectors in a real inner product space, `b*ᵢ` their Gram–Schmidt
orthogonalisation and `μᵢⱼ = ⟪bᵢ, b*ⱼ⟫ / ‖b*ⱼ‖²`.

* `inner_gs_sum` : `⟪b*ₖ, ∑ cᵢ bᵢ⟫ = cₖ ‖b*ₖ‖²` when `cᵢ = 0` for `i > k`;
* `norm_gs_le` : if `c` is an integer vector whose last nonzero entry is `cₖ`, then
  `‖b*ₖ‖ ≤ ‖∑ cᵢ bᵢ‖`; hence every nonzero lattice vector is at least `minᵢ ‖b*ᵢ‖` long;
* `norm_gs_sq_le_pow` : under size reduction `|μ_{i+1,i}| ≤ 1/2` and the **Lovász condition**
  `δ ‖b*ᵢ‖² ≤ ‖b*_{i+1}‖² + μ_{i+1,i}² ‖b*ᵢ‖²` (with `δ > 1/4`),
  `‖b₀‖² ≤ αᵏ ‖b*ₖ‖²` where `α = 1 / (δ - 1/4)`;
* `lll_approx` (**Lenstra–Lenstra–Lovász**): for `1/4 < δ ≤ 1`, every nonzero lattice
  vector `v` satisfies `‖b₀‖² ≤ α^{n-1} ‖v‖²`; for the classical `δ = 3/4`, `‖b₀‖ ≤ 2^{(n-1)/2} λ₁`.

## References

* A. K. Lenstra, H. W. Lenstra, L. Lovász, *Factoring polynomials with rational coefficients*,
  Math. Ann. 261 (1982).
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- The Gram–Schmidt vectors `b*ᵢ`. -/
noncomputable abbrev gs : ℕ → E := gramSchmidt ℝ b

/-- The Gram–Schmidt coefficients `μᵢⱼ = ⟪bᵢ, b*ⱼ⟫ / ‖b*ⱼ‖²`. -/
noncomputable def μ (i j : ℕ) : ℝ := ⟪b i, gs b j⟫ / ‖gs b j‖ ^ 2

/-- `⟪b*ₖ, bₖ⟫ = ‖b*ₖ‖²`. -/
theorem inner_gs_self (k : ℕ) : ⟪gs b k, b k⟫ = ‖gs b k‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b k]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [sum_eq_zero fun i hi => ?_, add_zero]
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (mem_Iio.1 hi)), mul_zero]

/-- Only the last nonzero coefficient survives in `⟪b*ₖ, ∑ cᵢ bᵢ⟫`. -/
theorem inner_gs_sum {n k : ℕ} (hk : k < n) (c : ℕ → ℝ) (hc : ∀ i, k < i → c i = 0) :
    ⟪gs b k, ∑ i ∈ range n, c i • b i⟫ = c k * ‖gs b k‖ ^ 2 := by
  rw [inner_sum, sum_eq_single k]
  · rw [inner_smul_right, inner_gs_self]
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · rw [inner_smul_right, gramSchmidt_inv_triangular ℝ b h, mul_zero]
    · rw [hc i h, zero_smul, inner_zero_right]
  · intro h; exact absurd (mem_range.2 hk) h

/-- A lattice vector whose last nonzero coefficient is `cₖ` is at least `‖b*ₖ‖` long. -/
theorem norm_gs_le {n k : ℕ} (hk : k < n) (c : ℕ → ℤ) (hck : c k ≠ 0)
    (hc : ∀ i, k < i → c i = 0) : ‖gs b k‖ ≤ ‖∑ i ∈ range n, (c i : ℝ) • b i‖ := by
  set v := ∑ i ∈ range n, (c i : ℝ) • b i
  have hin := inner_gs_sum b hk (fun i => (c i : ℝ)) (fun i hi => by simp [hc i hi])
  have h1 : (1 : ℝ) ≤ |(c k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hck
  have hcs := abs_real_inner_le_norm (gs b k) v
  rw [hin, abs_mul, abs_of_nonneg (sq_nonneg ‖gs b k‖)] at hcs
  rcases (norm_nonneg (gs b k)).lt_or_eq with hpos | hzero
  · have : ‖gs b k‖ ^ 2 ≤ ‖gs b k‖ * ‖v‖ := by nlinarith
    nlinarith
  · rw [← hzero]; exact norm_nonneg _

/-- Every lattice vector with a nonzero coefficient among the first `n` is at least as long as
some `b*ₖ`, `k < n`. -/
theorem exists_norm_gs_le {n : ℕ} (c : ℕ → ℤ) (hc : ∃ i < n, c i ≠ 0)
    (hcn : ∀ i, n ≤ i → c i = 0) :
    ∃ k < n, ‖gs b k‖ ≤ ‖∑ i ∈ range n, (c i : ℝ) • b i‖ := by
  classical
  set s := (range n).filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hc
    exact ⟨i, mem_filter.2 ⟨mem_range.2 hi, hci⟩⟩
  set k := s.max' hs
  have hks := s.max'_mem hs
  have hkn := mem_range.1 (mem_filter.1 hks).1
  refine ⟨k, hkn, norm_gs_le b hkn c (mem_filter.1 hks).2 fun i hi => ?_⟩
  by_contra hne
  by_cases hin : i < n
  · have := s.le_max' i (mem_filter.2 ⟨mem_range.2 hin, hne⟩)
    omega
  · exact hne (hcn i (by omega))

/-- Size reduction and the Lovász condition give `‖b*_{i+1}‖² ≥ (δ - 1/4) ‖b*ᵢ‖²`. -/
theorem lovasz_step {δ : ℝ} {i : ℕ} (hsize : |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2) :
    (δ - 1 / 4) * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 := by
  have hμ : μ b (i + 1) i ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.1 hsize).1 (abs_le.1 hsize).2
    linarith
  nlinarith [sq_nonneg ‖gs b i‖]

/-- `b*₀ = b₀`. -/
theorem gs_zero : gs b 0 = b 0 := gramSchmidt_bot ℝ b

/-- `‖b₀‖² ≤ αᵏ ‖b*ₖ‖²` with `α = 1 / (δ - 1/4)`. -/
theorem norm_gs_sq_le_pow {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ)
    (hsize : ∀ i, i + 1 < n → |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2) :
    ∀ k < n, ‖b 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ k * ‖gs b k‖ ^ 2 := by
  have hd : 0 < δ - 1 / 4 := by linarith
  intro k hk
  induction k with
  | zero => rw [gs_zero]; simp
  | succ k ih =>
    have h := lovasz_step b (hsize k hk) (hlov k hk)
    have ih' := ih (by omega)
    rw [pow_succ]
    have : ‖gs b k‖ ^ 2 ≤ 1 / (δ - 1 / 4) * ‖gs b (k + 1)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]; linarith
    calc ‖b 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ k * ‖gs b k‖ ^ 2 := ih'
      _ ≤ (1 / (δ - 1 / 4)) ^ k * (1 / (δ - 1 / 4) * ‖gs b (k + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **The LLL approximation guarantee**: for an LLL-reduced basis, `‖b₀‖² ≤ α^{n-1} ‖v‖²`
for every nonzero lattice vector `v = ∑ cᵢ bᵢ`. -/
theorem lll_approx {n : ℕ} {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hsize : ∀ i, i + 1 < n → |μ b (i + 1) i| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n →
      δ * ‖gs b i‖ ^ 2 ≤ ‖gs b (i + 1)‖ ^ 2 + μ b (i + 1) i ^ 2 * ‖gs b i‖ ^ 2)
    (c : ℕ → ℤ) (hc : ∃ i < n, c i ≠ 0) (hcn : ∀ i, n ≤ i → c i = 0) :
    ‖b 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ (n - 1) * ‖∑ i ∈ range n, (c i : ℝ) • b i‖ ^ 2 := by
  have hd : 0 < δ - 1 / 4 := by linarith
  have hα : 1 ≤ 1 / (δ - 1 / 4) := by rw [le_div_iff₀ hd]; linarith
  obtain ⟨k, hk, hle⟩ := exists_norm_gs_le b c hc hcn
  have h1 := norm_gs_sq_le_pow b hδ hsize hlov k hk
  have h2 : ‖gs b k‖ ^ 2 ≤ ‖∑ i ∈ range n, (c i : ℝ) • b i‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine h1.trans (mul_le_mul (pow_le_pow_right₀ hα (by omega)) h2 (sq_nonneg _)
    (by positivity))

end LLLReduction
