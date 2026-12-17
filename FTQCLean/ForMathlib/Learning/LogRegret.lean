/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Logarithmic regret for strongly convex online optimization

If every loss `ℓₜ` is `μ`-strongly convex, online gradient descent with the decreasing step
`ηₜ = 1/(μ(t+1))` has regret `O(log T)` instead of `O(√T)`.

**Theorem** (`StronglyConvexOGD.regret_le_log`; Hazan, Agarwal and Kale 2007). If
`ℓₜ(wₜ) - ℓₜ(u) ≤ ⟪gₜ, wₜ - u⟫ - μ/2 ‖wₜ - u‖²` and `‖gₜ‖ ≤ G`, then
`∑_{t<T} (ℓₜ(wₜ) - ℓₜ(u)) ≤ G²/(2μ) · (1 + log T)`.

The proof is an exact telescoping identity (`StronglyConvexOGD.telescope`). The strong-convexity
terms `-μ/2 ‖wₜ - u‖²` exactly absorb the growth of the coefficients `1/(2ηₜ) = μ(t+1)/2`, so
only the harmonic sum `∑ ηₜ ‖gₜ‖²/2` remains. This bound does not even depend on the initial
point.

## References

* E. Hazan, A. Agarwal and S. Kale, *Logarithmic regret algorithms for online convex
  optimization*, Machine Learning 69 (2007).
-/

open Finset

namespace StronglyConvexOGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Online gradient descent with step `1/(μ(t+1))`. -/
noncomputable def iter (μ : ℝ) (g : ℕ → E) (w₀ : E) : ℕ → E
  | 0 => w₀
  | t + 1 => iter μ g w₀ t - (1 / (μ * (t + 1))) • g t

/-- **Exact telescoping identity** for strongly convex OGD. -/
theorem telescope {μ : ℝ} (hμ : 0 < μ) (g : ℕ → E) (w₀ u : E) (n : ℕ) :
    ∑ t ∈ range n, (inner ℝ (g t) (iter μ g w₀ t - u) - μ / 2 * ‖iter μ g w₀ t - u‖ ^ 2) =
      -(μ * n / 2) * ‖iter μ g w₀ n - u‖ ^ 2 +
        ∑ t ∈ range n, ‖g t‖ ^ 2 / (2 * μ * (t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have hw : iter μ g w₀ (n + 1) - u = (iter μ g w₀ n - u) - (1 / (μ * (n + 1))) • g n := by
      simp only [iter]; abel
    rw [hw, norm_sub_smul_sq, real_inner_comm]
    push_cast
    field_simp
    ring

/-- **Logarithmic regret** of online gradient descent on `μ`-strongly convex losses. -/
theorem regret_le_log {μ G : ℝ} (hμ : 0 < μ) {ℓ : ℕ → E → ℝ} {g : ℕ → E} {w₀ u : E}
    (hg : ∀ t, ‖g t‖ ≤ G)
    (hsub : ∀ t, ℓ t (iter μ g w₀ t) - ℓ t u ≤
      inner ℝ (g t) (iter μ g w₀ t - u) - μ / 2 * ‖iter μ g w₀ t - u‖ ^ 2) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (iter μ g w₀ t) - ℓ t u) ≤ G ^ 2 / (2 * μ) * (1 + Real.log T) := by
  refine (sum_le_sum fun t _ => hsub t).trans ?_
  rw [telescope hμ]
  have h0 : 0 ≤ μ * T / 2 * ‖iter μ g w₀ T - u‖ ^ 2 := by positivity
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0)
  have hh : ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * μ * (t + 1)) ≤
      G ^ 2 / (2 * μ) * ∑ t ∈ range T, ((t + 1 : ℕ) : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have h1 : ‖g t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
    have : G ^ 2 / (2 * μ) * ((t + 1 : ℕ) : ℝ)⁻¹ = G ^ 2 / (2 * μ * (t + 1)) := by
      push_cast; field_simp
    rw [this]
    gcongr
  have hH : ∑ t ∈ range T, ((t + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log T := by
    have := harmonic_le_one_add_log T
    simpa [harmonic] using this
  have : G ^ 2 / (2 * μ) * ∑ t ∈ range T, ((t + 1 : ℕ) : ℝ)⁻¹ ≤
      G ^ 2 / (2 * μ) * (1 + Real.log T) := mul_le_mul_of_nonneg_left hH (by positivity)
  linarith

end StronglyConvexOGD
