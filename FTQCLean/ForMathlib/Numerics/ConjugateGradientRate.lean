/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.ChebyshevAcceleration

/-!
# Convergence rate of Krylov methods for positive definite systems

Let `T` be self-adjoint with spectrum in `[m, M]`, `0 < m < M`, and let `e₀` be the initial
error of an iteration for `T x = b`, so that the initial residual is `r₀ = T e₀`. The Krylov
space is `𝒦_k = span{r₀, T r₀, …, T^{k-1} r₀}` and the energy norm is `‖z‖_T² = ⟨T z, z⟩`.

* `sub_polyApply_mem_krylov`: if `q(0) = 1` and `deg q ≤ k`, then `e₀ - q(T) e₀ ∈ 𝒦_k`.
* `energy_polyApply_le`: `‖q(T) z‖_T ≤ max_j |q(λⱼ)| ‖z‖_T` (as squares).
* `exists_krylov_energy_le`: some `y ∈ 𝒦_k` has
  `‖e₀ - y‖_T ≤ 2 ((√M - √m)/(√M + √m))^k ‖e₀‖_T`.
* `conjugate_gradient_rate`: hence any `y ∈ 𝒦_k` minimising the energy error over `𝒦_k`, such as
  the `k`-th conjugate gradient iterate, has error at most `2 ((√κ - 1)/(√κ + 1))^k` times the
  initial error in the energy norm, `κ = M/m`.

## References

* M. R. Hestenes and E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952).
* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., 2003), Theorem 6.29.
-/

open RCLike Module Finset CourantFischer Polynomial Real ChebyshevAcceleration

namespace ConjugateGradientRate

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The Krylov space `span{r, T r, …, T^{k-1} r}`. -/
def krylov (T : E →ₗ[𝕜] E) (r : E) (k : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : Fin k => (T ^ (i : ℕ)) r)

omit [FiniteDimensional 𝕜 E] in
lemma pow_mem_krylov (r : E) {i k : ℕ} (hi : i < k) : (T ^ i) r ∈ krylov T r k :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

omit [FiniteDimensional 𝕜 E] in
/-- `e - q(T) e ∈ 𝒦_k(T e)` when `q(0) = 1` and `deg q ≤ k`. -/
theorem sub_polyApply_mem_krylov (q : ℝ[X]) {k : ℕ} (hdeg : q.natDegree ≤ k)
    (h0 : q.eval 0 = 1) (e : E) : e - polyApply q T e ∈ krylov T (T e) k := by
  have hc0 : q.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, h0]
  rw [polyApply, sum_range_succ', hc0, pow_zero, Module.End.one_apply, ofReal_one, one_smul,
    sub_add_cancel_right, ← sum_neg_distrib]
  refine Submodule.sum_mem _ fun i hi => Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
  rw [pow_succ, Module.End.mul_apply]
  exact pow_mem_krylov (T := T) (T e) (by rw [mem_range] at hi; omega)

/-- The energy of `q(T) z` in eigencoordinates. -/
theorem energy_polyApply_le (q : ℝ[X]) {ρ : ℝ} (hnn : ∀ j, 0 ≤ hT.eigenvalues hn j)
    (h : ∀ j, |q.eval (hT.eigenvalues hn j)| ≤ ρ) (z : E) :
    re (inner 𝕜 (T (polyApply q T z)) (polyApply q T z)) ≤ ρ ^ 2 * re (inner 𝕜 (T z) z) := by
  rw [re_inner_eq hn hT, re_inner_eq hn hT, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [coord_polyApply, norm_mul, norm_ofReal, mul_pow, sq_abs]
  have hq : q.eval (hT.eigenvalues hn j) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  have := mul_le_mul_of_nonneg_right hq
    (mul_nonneg (hnn j) (sq_nonneg ‖coord hn hT z j‖))
  nlinarith

/-- Some element of the Krylov space approximates `e₀` to the Chebyshev rate in energy norm. -/
theorem exists_krylov_energy_le {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hspec : ∀ j, m ≤ hT.eigenvalues hn j ∧ hT.eigenvalues hn j ≤ M) (k : ℕ) (e₀ : E) :
    ∃ y ∈ krylov T (T e₀) k, re (inner 𝕜 (T (e₀ - y)) (e₀ - y)) ≤
      (2 * ((√M - √m) / (√M + √m)) ^ k) ^ 2 * re (inner 𝕜 (T e₀) e₀) := by
  obtain ⟨q, hdeg, h0, hq⟩ := exists_poly hm hmM k
  refine ⟨e₀ - polyApply q T e₀, sub_polyApply_mem_krylov q hdeg h0 e₀, ?_⟩
  rw [sub_sub_cancel]
  exact energy_polyApply_le hn hT q (fun j => hm.le.trans (hspec j).1)
    (fun j => hq _ (hspec j).1 (hspec j).2) e₀

/-- **Convergence of the conjugate gradient method**: an energy-optimal Krylov approximation
`y ∈ 𝒦_k` has `‖e₀ - y‖_T² ≤ (2 ((√κ - 1)/(√κ + 1))^k)² ‖e₀‖_T²`. -/
theorem conjugate_gradient_rate {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hspec : ∀ j, m ≤ hT.eigenvalues hn j ∧ hT.eigenvalues hn j ≤ M) (k : ℕ) (e₀ y : E)
    (hopt : ∀ z ∈ krylov T (T e₀) k,
      re (inner 𝕜 (T (e₀ - y)) (e₀ - y)) ≤ re (inner 𝕜 (T (e₀ - z)) (e₀ - z))) :
    re (inner 𝕜 (T (e₀ - y)) (e₀ - y)) ≤
      (2 * ((√M - √m) / (√M + √m)) ^ k) ^ 2 * re (inner 𝕜 (T e₀) e₀) := by
  obtain ⟨z, hz, hle⟩ := exists_krylov_energy_le hn hT hm hmM hspec k e₀
  exact (hopt z hz).trans hle

end ConjugateGradientRate
