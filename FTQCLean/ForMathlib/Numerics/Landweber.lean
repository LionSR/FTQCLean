/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Landweber iteration

To solve `A x = b` (or its least-squares problem) for a linear map `A : E → F` between real
inner product spaces with adjoint `Aᵀ`, the **Landweber iteration** is
`x_{k+1} = x_k + ω Aᵀ (b - A x_k)`, gradient descent on `½ ‖A x - b‖²`. Suppose `b = A x*` and
`‖Aᵀ y‖² ≤ β ‖y‖²`, and let `e_k = x_k - x*`.

* `err_succ`: `e_{k+1} = e_k - ω Aᵀ A e_k`;
* `norm_sq_err_succ_le`: `‖e_{k+1}‖² ≤ ‖e_k‖² - ω (2 - ω β) ‖A e_k‖²`;
* `fejer`: for `0 < ω < 2/β` the error is **Fejér monotone**, `‖e_{k+1}‖ ≤ ‖e_k‖`;
* `sum_residual_le`: `ω (2 - ω β) ∑_{k<K} ‖A e_k‖² ≤ ‖e_0‖²`, so the residuals are square
  summable and tend to zero;
* `min_residual_le`: some `k < K` has `‖A x_k - b‖² ≤ ‖e_0‖² / (ω (2 - ω β) K)`.

## References

* L. Landweber, *An iteration formula for Fredholm integral equations of the first kind*,
  Amer. J. Math. 73 (1951).
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Ch. 6.
-/

open Finset RealInnerProductSpace

namespace Landweber

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (A : E →ₗ[ℝ] F) (At : F →ₗ[ℝ] E) (b : F) (ω : ℝ)

/-- The Landweber iterates. -/
def iter (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => iter x₀ k + ω • At (b - A (iter x₀ k))

variable {A At b ω}

theorem err_succ {xs : E} (hb : b = A xs) (x₀ : E) (k : ℕ) :
    iter A At b ω x₀ (k + 1) - xs = (iter A At b ω x₀ k - xs) - ω • At (A (iter A At b ω x₀ k - xs))
    := by
  simp only [iter, hb, map_sub, smul_sub]
  abel

/-- **One Landweber step**. -/
theorem norm_sq_err_succ_le (hadj : ∀ x y, ⟪A x, y⟫ = ⟪x, At y⟫) {β : ℝ}
    (hβ : ∀ y, ‖At y‖ ^ 2 ≤ β * ‖y‖ ^ 2) {xs : E} (hb : b = A xs) (x₀ : E) (k : ℕ) :
    ‖iter A At b ω x₀ (k + 1) - xs‖ ^ 2 ≤
      ‖iter A At b ω x₀ k - xs‖ ^ 2 - ω * (2 - ω * β) * ‖A (iter A At b ω x₀ k - xs)‖ ^ 2 := by
  rw [err_succ hb]
  set e := iter A At b ω x₀ k - xs
  have h1 : ‖e - ω • At (A e)‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * ω * ⟪e, At (A e)⟫ + ω ^ 2 * ‖At (A e)‖ ^ 2 := by
    rw [@norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ⟪e, At (A e)⟫ = ‖A e‖ ^ 2 := by
    rw [← hadj, real_inner_self_eq_norm_sq]
  rw [h1, h2]
  have := hβ (A e)
  nlinarith [sq_nonneg ω]

/-- **Fejér monotonicity**. -/
theorem fejer (hadj : ∀ x y, ⟪A x, y⟫ = ⟪x, At y⟫) {β : ℝ}
    (hβ : ∀ y, ‖At y‖ ^ 2 ≤ β * ‖y‖ ^ 2) (hω : 0 ≤ ω) (hωβ : ω * β ≤ 2) {xs : E}
    (hb : b = A xs) (x₀ : E) (k : ℕ) :
    ‖iter A At b ω x₀ (k + 1) - xs‖ ≤ ‖iter A At b ω x₀ k - xs‖ := by
  have h := norm_sq_err_succ_le (ω := ω) hadj hβ hb x₀ k
  have : 0 ≤ ω * (2 - ω * β) * ‖A (iter A At b ω x₀ k - xs)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hω (by linarith)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- **Square-summable residuals**. -/
theorem sum_residual_le (hadj : ∀ x y, ⟪A x, y⟫ = ⟪x, At y⟫) {β : ℝ}
    (hβ : ∀ y, ‖At y‖ ^ 2 ≤ β * ‖y‖ ^ 2) {xs : E} (hb : b = A xs) (x₀ : E)
    (K : ℕ) :
    ω * (2 - ω * β) * ∑ k ∈ range K, ‖A (iter A At b ω x₀ k) - b‖ ^ 2 ≤ ‖x₀ - xs‖ ^ 2 := by
  have hres : ∀ k, A (iter A At b ω x₀ k) - b = A (iter A At b ω x₀ k - xs) := by
    intro k; rw [hb, map_sub]
  simp only [hres]
  have key : ∀ K, ‖iter A At b ω x₀ K - xs‖ ^ 2 +
      ω * (2 - ω * β) * ∑ k ∈ range K, ‖A (iter A At b ω x₀ k - xs)‖ ^ 2 ≤ ‖x₀ - xs‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ, mul_add]
      have := norm_sq_err_succ_le (ω := ω) hadj hβ hb x₀ K
      linarith
  linarith [key K, sq_nonneg ‖iter A At b ω x₀ K - xs‖]

/-- **The best residual after `K` steps**. -/
theorem min_residual_le (hadj : ∀ x y, ⟪A x, y⟫ = ⟪x, At y⟫) {β : ℝ}
    (hβ : ∀ y, ‖At y‖ ^ 2 ≤ β * ‖y‖ ^ 2) (hω : 0 < ω) (hωβ : ω * β < 2) {xs : E}
    (hb : b = A xs) (x₀ : E) {K : ℕ} (hK : 0 < K) :
    ∃ k < K, ‖A (iter A At b ω x₀ k) - b‖ ^ 2 ≤ ‖x₀ - xs‖ ^ 2 / (ω * (2 - ω * β) * K) := by
  have hc : 0 < ω * (2 - ω * β) := mul_pos hω (by linarith)
  have hsum := sum_residual_le (ω := ω) hadj hβ hb x₀ K
  by_contra hcon
  push Not at hcon
  have hlt : ∑ _k ∈ range K, ‖x₀ - xs‖ ^ 2 / (ω * (2 - ω * β) * K) <
      ∑ k ∈ range K, ‖A (iter A At b ω x₀ k) - b‖ ^ 2 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hK.ne') fun k hk => hcon k (mem_range.1 hk)
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have : (K : ℝ) * (‖x₀ - xs‖ ^ 2 / (ω * (2 - ω * β) * K)) = ‖x₀ - xs‖ ^ 2 / (ω * (2 - ω * β))
    := by field_simp
  rw [this] at hlt
  have := (div_lt_iff₀' hc).1 hlt
  linarith

end Landweber
