/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.KyFan

/-!
# Optimality of principal component analysis

Let `x_a` (`a ∈ α`) be data points in a finite-dimensional inner product space, and let
`S y = ∑ₐ ⟪x_a, y⟫ x_a` be the scatter operator (`scatter`), which is self-adjoint and
positive.  For an orthonormal family `u₁, …, u_k`, the projection is `P y = ∑ⱼ ⟪uⱼ, y⟫ uⱼ`.

* `norm_sub_proj_sq`: `‖y - P y‖² = ‖y‖² - ∑ⱼ |⟪uⱼ, y⟫|²`;
* `re_inner_scatter`: `re ⟪S u, u⟫ = ∑ₐ |⟪x_a, u⟫|²`, the variance captured along `u`;
* `recon_eq`: the total reconstruction error is `∑ₐ ‖x_a‖² - ∑ⱼ re ⟪S uⱼ, uⱼ⟫`.

**Theorem** (`recon_ge`, `recon_eigenvectors`).  Let `λ₀ ≥ λ₁ ≥ ⋯` be the eigenvalues of `S`.
Every orthonormal family of size `k` has reconstruction error at least
`∑ₐ ‖x_a‖² - (λ₀ + ⋯ + λ_{k-1})`, and the top `k` eigenvectors of `S` attain this bound.
So the principal subspace is an optimal `k`-dimensional linear approximation of the data.
This is the variational content of the Eckart–Young theorem, derived here from Ky Fan's
inequality.

## References

* K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*,
  PNAS 35 (1949).
* C. Eckart and G. Young, *The approximation of one matrix by another of lower rank*,
  Psychometrika 1 (1936).
-/

open RCLike Module Finset

namespace PCAOptimality

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {α : Type*} [Fintype α]

/-- The scatter operator `S y = ∑ₐ ⟪x_a, y⟫ x_a`. -/
noncomputable def scatter (x : α → E) : E →ₗ[𝕜] E :=
  ∑ a, (innerₛₗ 𝕜 (x a)).smulRight (x a)

lemma scatter_apply (x : α → E) (y : E) :
    scatter (𝕜 := 𝕜) x y = ∑ a, inner 𝕜 (x a) y • x a := by
  simp [scatter]

lemma inner_scatter_left (x : α → E) (y z : E) :
    inner 𝕜 (scatter (𝕜 := 𝕜) x y) z = ∑ a, inner 𝕜 y (x a) * inner 𝕜 (x a) z := by
  rw [scatter_apply, sum_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, inner_conj_symm]

lemma isSymmetric_scatter (x : α → E) : (scatter (𝕜 := 𝕜) x).IsSymmetric := by
  intro y z
  rw [inner_scatter_left, scatter_apply, inner_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_smul_right, mul_comm]

/-- The variance captured along `u`. -/
lemma re_inner_scatter (x : α → E) (u : E) :
    re (inner 𝕜 (scatter (𝕜 := 𝕜) x u) u) = ∑ a, ‖inner 𝕜 (x a) u‖ ^ 2 := by
  rw [inner_scatter_left, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← inner_conj_symm, RCLike.conj_mul, ← ofReal_pow, ofReal_re]

/-- The orthogonal projection onto the span of an orthonormal family. -/
noncomputable def proj {ι : Type*} [Fintype ι] (u : ι → E) (y : E) : E :=
  ∑ j, inner 𝕜 (u j) y • u j

/-- **Pythagoras** for the projection onto an orthonormal family. -/
theorem norm_sub_proj_sq {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u) (y : E) :
    ‖y - proj (𝕜 := 𝕜) u y‖ ^ 2 = ‖y‖ ^ 2 - ∑ j, ‖inner 𝕜 (u j) y‖ ^ 2 := by
  have h1 : re (inner 𝕜 y (proj (𝕜 := 𝕜) u y)) = ∑ j, ‖inner 𝕜 (u j) y‖ ^ 2 := by
    rw [proj, inner_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, ← inner_conj_symm y, RCLike.mul_conj, ← ofReal_pow, ofReal_re]
  have h2 : ‖proj (𝕜 := 𝕜) u y‖ ^ 2 = ∑ j, ‖inner 𝕜 (u j) y‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), proj, hu.inner_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [RCLike.conj_mul, ← ofReal_pow, ofReal_re]
  rw [@norm_sub_sq 𝕜, h1, h2]
  ring

/-- The total reconstruction error in terms of the captured variance. -/
theorem recon_eq {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u) (x : α → E) :
    ∑ a, ‖x a - proj (𝕜 := 𝕜) u (x a)‖ ^ 2 =
      ∑ a, ‖x a‖ ^ 2 - ∑ j, re (inner 𝕜 (scatter (𝕜 := 𝕜) x (u j)) (u j)) := by
  simp only [norm_sub_proj_sq hu, sum_sub_distrib, re_inner_scatter]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  rw [← norm_inner_symm]

variable [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n)

/-- **PCA lower bound.**  Any orthonormal family of size `k` has reconstruction error at least
`∑ ‖x_a‖² - (λ₀ + ⋯ + λ_{k-1})`. -/
theorem recon_ge {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u) (x : α → E) :
    ∑ a, ‖x a‖ ^ 2 - ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < Fintype.card ι),
        (isSymmetric_scatter (𝕜 := 𝕜) x).eigenvalues hn j ≤
      ∑ a, ‖x a - proj (𝕜 := 𝕜) u (x a)‖ ^ 2 := by
  rw [recon_eq hu]
  have := KyFan.sum_le hn (isSymmetric_scatter (𝕜 := 𝕜) x) u hu
  linarith

/-- **PCA optimality.**  The top `k` eigenvectors of the scatter operator attain the bound. -/
theorem recon_eigenvectors (x : α → E) (k : ℕ) :
    ∑ a, ‖x a - proj (𝕜 := 𝕜)
        (fun j : (univ.filter fun j : Fin n => (j : ℕ) < k) =>
          (isSymmetric_scatter (𝕜 := 𝕜) x).eigenvectorBasis hn j) (x a)‖ ^ 2 =
      ∑ a, ‖x a‖ ^ 2 - ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k),
        (isSymmetric_scatter (𝕜 := 𝕜) x).eigenvalues hn j := by
  set hS := isSymmetric_scatter (𝕜 := 𝕜) x
  have hu : Orthonormal 𝕜 (fun j : (univ.filter fun j : Fin n => (j : ℕ) < k) =>
      hS.eigenvectorBasis hn j) :=
    (hS.eigenvectorBasis hn).orthonormal.comp _ Subtype.val_injective
  rw [recon_eq hu, ← KyFan.sum_eigenvectors hn hS k]
  congr 1
  exact sum_coe_sort _ (fun j => re (inner 𝕜 (scatter (𝕜 := 𝕜) x (hS.eigenvectorBasis hn j))
    (hS.eigenvectorBasis hn j)))

end PCAOptimality
