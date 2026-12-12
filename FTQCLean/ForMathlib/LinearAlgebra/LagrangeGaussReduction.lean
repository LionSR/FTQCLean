/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLBasis

/-!
# Lagrange–Gauss reduced bases of planar lattices

A basis `b₀, b₁` is *Lagrange–Gauss reduced* if `‖b₀‖ ≤ ‖b₁‖` and `|μ₁₀| ≤ 1/2`, where
`μ₁₀ = ⟪b₁, b₀⟫ / ‖b₀‖²`. Then the basis realises both successive minima of the lattice
`ℤ b₀ + ℤ b₁`:

* `norm_sq_comb` : `‖c₀ b₀ + c₁ b₁‖² = (c₀ + c₁ μ)² ‖b*₀‖² + c₁² ‖b*₁‖²`;
* `norm_le_of_reduced` : `‖b₀‖ ≤ ‖v‖` for every nonzero lattice vector `v`;
* `norm_b₁_le_of_reduced` : `‖b₁‖ ≤ ‖v‖` for every lattice vector `v ∉ ℤ b₀`.
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- `b₁ = b*₁ + μ₁₀ b*₀`. -/
theorem b_one : b 1 = gs b 1 + μ b 1 0 • gs b 0 := by
  rw [b_eq b 1, show (Iio 1 : Finset ℕ) = {0} by ext j; simp, sum_singleton]

/-- `‖c₀ b₀ + c₁ b₁‖² = (c₀ + c₁ μ)² ‖b*₀‖² + c₁² ‖b*₁‖²`. -/
theorem norm_sq_comb (c₀ c₁ : ℝ) :
    ‖c₀ • b 0 + c₁ • b 1‖ ^ 2 =
      (c₀ + c₁ * μ b 1 0) ^ 2 * ‖gs b 0‖ ^ 2 + c₁ ^ 2 * ‖gs b 1‖ ^ 2 := by
  have hv : c₀ • b 0 + c₁ • b 1 = (c₀ + c₁ * μ b 1 0) • gs b 0 + c₁ • gs b 1 := by
    rw [b_one b, ← gs_zero b]
    module
  have horth : ⟪gs b 0, gs b 1⟫ = 0 := gramSchmidt_orthogonal ℝ b (by norm_num)
  have horth' : ⟪gs b 1, gs b 0⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [hv, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq]
  ring

/-- `‖b₁‖² = μ² ‖b*₀‖² + ‖b*₁‖²`. -/
theorem norm_b_one_sq : ‖b 1‖ ^ 2 = μ b 1 0 ^ 2 * ‖gs b 0‖ ^ 2 + ‖gs b 1‖ ^ 2 := by
  have := norm_sq_comb b 0 1
  simp only [zero_smul, one_smul, zero_add, one_mul, one_pow] at this
  rw [this]

/-- `‖b₀‖ ≤ ‖b₁‖` forces `‖b*₁‖² ≥ (1 - μ²) ‖b*₀‖²`. -/
theorem gs_one_ge (hred : ‖b 0‖ ≤ ‖b 1‖) :
    (1 - μ b 1 0 ^ 2) * ‖gs b 0‖ ^ 2 ≤ ‖gs b 1‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hred 2
  rw [norm_b_one_sq b, ← gs_zero b] at h
  linarith

/-- For an integer `c` and `|m| ≤ 1/2`, `m² ≤ (c + m)²`. -/
theorem sq_le_int_add_sq (c : ℤ) {m : ℝ} (hm : |m| ≤ 1 / 2) : m ^ 2 ≤ ((c : ℝ) + m) ^ 2 := by
  have hm' := abs_le.1 hm
  rcases (show c = 0 ∨ 1 ≤ c ∨ c ≤ -1 by omega) with h | h | h
  · simp [h]
  · have : (1 : ℝ) ≤ c := by exact_mod_cast h
    nlinarith
  · have : (c : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith

/-- **A reduced basis vector `b₁` is shortest outside `ℤ b₀`.** -/
theorem norm_b₁_le_of_reduced (hred : ‖b 0‖ ≤ ‖b 1‖) (hμ : |μ b 1 0| ≤ 1 / 2) (c₀ c₁ : ℤ)
    (hc₁ : c₁ ≠ 0) : ‖b 1‖ ≤ ‖(c₀ : ℝ) • b 0 + (c₁ : ℝ) • b 1‖ := by
  have hG₀ : 0 ≤ ‖gs b 0‖ ^ 2 := sq_nonneg _
  have hG := gs_one_ge b hred
  have hm2 : μ b 1 0 ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.1 hμ).1 (abs_le.1 hμ).2
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_comb, norm_b_one_sq]
  rcases (show c₁ = 1 ∨ c₁ = -1 ∨ (2 ≤ c₁ ∨ c₁ ≤ -2) by omega) with h | h | h
  · subst h
    have := sq_le_int_add_sq c₀ hμ
    push_cast
    nlinarith
  · subst h
    have := sq_le_int_add_sq (-c₀) hμ
    push_cast at this ⊢
    nlinarith
  all_goals
    have hc4 : (4 : ℝ) ≤ (c₁ : ℝ) ^ 2 := by
      rcases h with h | h
      · have h2 : (2 : ℝ) ≤ c₁ := by exact_mod_cast h
        nlinarith
      · have h2 : (c₁ : ℝ) ≤ -2 := by exact_mod_cast h
        nlinarith
    have e1 : 4 * ‖gs b 1‖ ^ 2 ≤ (c₁ : ℝ) ^ 2 * ‖gs b 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc4 (sq_nonneg _)
    have e2 : 0 ≤ (1 / 4 - μ b 1 0 ^ 2) * ‖gs b 0‖ ^ 2 :=
      mul_nonneg (by linarith) hG₀
    have e3 : 0 ≤ ((c₀ : ℝ) + c₁ * μ b 1 0) ^ 2 * ‖gs b 0‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) hG₀
    nlinarith

/-- **A reduced basis vector `b₀` is a shortest nonzero lattice vector.** -/
theorem norm_le_of_reduced (hred : ‖b 0‖ ≤ ‖b 1‖) (hμ : |μ b 1 0| ≤ 1 / 2) (c₀ c₁ : ℤ)
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) : ‖b 0‖ ≤ ‖(c₀ : ℝ) • b 0 + (c₁ : ℝ) • b 1‖ := by
  by_cases hc₁ : c₁ = 0
  · have hc₀ : c₀ ≠ 0 := hc.resolve_right (not_not.2 hc₁)
    rw [hc₁, Int.cast_zero, zero_smul, add_zero, norm_smul]
    have : (1 : ℝ) ≤ ‖(c₀ : ℝ)‖ := by
      rw [Real.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc₀
    nlinarith [norm_nonneg (b 0)]
  · exact hred.trans (norm_b₁_le_of_reduced b hred hμ c₀ c₁ hc₁)

end LLLReduction
