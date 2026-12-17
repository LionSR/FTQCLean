/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.ResidualEigenvalueBound

/-!
# The Davis–Kahan `sin θ` bound for eigenvectors

Let `T` be self-adjoint with orthonormal eigenbasis `uⱼ` and eigenvalues `λⱼ`.  Fix a set `J`
of indices, and suppose that every eigenvalue outside `J` is at least `δ` away from `μ`.

* `gap_le`: `δ² ∑_{j ∉ J} |⟪uⱼ, x⟫|² ≤ ‖T x - μ x‖²` for every `x`;
* `sin_sq_le`: for a unit vector `x`, the squared sine of the angle between `x` and
  `span {uⱼ : j ∈ J}`, namely `1 - ∑_{j ∈ J} |⟪uⱼ, x⟫|²`, is at most `‖T x - μ x‖² / δ²`;
* `davis_kahan`: if `x` is a unit eigenvector of a perturbed operator `S`, `S x = μ x`, then
  `sin² θ ≤ ‖(T - S) x‖² / δ²`.

So eigenvectors are stable under perturbations that are small relative to the spectral gap.
This is the basic tool behind the consistency of PCA and spectral clustering.

## References

* C. Davis and W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. 7 (1970).
-/

open RCLike Module Finset CourantFischer

namespace DavisKahan

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- Eigencoordinates are inner products with the eigenvectors. -/
lemma coord_eq (x : E) (j : Fin n) :
    coord hn hT x j = inner 𝕜 (hT.eigenvectorBasis hn j) x :=
  OrthonormalBasis.repr_apply_apply _ _ _

/-- The residual controls the weight outside the spectral window. -/
theorem gap_le {μ δ : ℝ} (hδ : 0 ≤ δ) (J : Finset (Fin n))
    (hgap : ∀ j ∉ J, δ ≤ |hT.eigenvalues hn j - μ|) (x : E) :
    δ ^ 2 * ∑ j ∈ Jᶜ, ‖coord hn hT x j‖ ^ 2 ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 := by
  rw [ResidualEigenvalueBound.norm_sub_smul_sq hn hT, mul_sum]
  calc ∑ j ∈ Jᶜ, δ ^ 2 * ‖coord hn hT x j‖ ^ 2
      ≤ ∑ j ∈ Jᶜ, (hT.eigenvalues hn j - μ) ^ 2 * ‖coord hn hT x j‖ ^ 2 := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (hT.eigenvalues hn j - μ)]
        exact pow_le_pow_left₀ hδ (hgap j (mem_compl.1 hj)) 2
    _ ≤ ∑ j, (hT.eigenvalues hn j - μ) ^ 2 * ‖coord hn hT x j‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

/-- For a unit vector, the weight outside `J` is the squared sine of the angle to the
eigenspace `span {uⱼ : j ∈ J}`. -/
lemma sum_compl_eq {x : E} (hx : ‖x‖ = 1) (J : Finset (Fin n)) :
    ∑ j ∈ Jᶜ, ‖coord hn hT x j‖ ^ 2 = 1 - ∑ j ∈ J, ‖coord hn hT x j‖ ^ 2 := by
  have h := norm_sq_eq hn hT x
  rw [hx, one_pow, ← sum_add_sum_compl J] at h
  linarith

/-- **`sin θ` bound** from the residual. -/
theorem sin_sq_le {μ δ : ℝ} (hδ : 0 < δ) (J : Finset (Fin n))
    (hgap : ∀ j ∉ J, δ ≤ |hT.eigenvalues hn j - μ|) {x : E} (hx : ‖x‖ = 1) :
    1 - ∑ j ∈ J, ‖inner 𝕜 (hT.eigenvectorBasis hn j) x‖ ^ 2 ≤
      ‖T x - (μ : 𝕜) • x‖ ^ 2 / δ ^ 2 := by
  have h := gap_le hn hT hδ.le J hgap x
  rw [sum_compl_eq hn hT hx] at h
  simp only [coord_eq] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Davis–Kahan.**  If `S x = μ x` with `‖x‖ = 1`, and the eigenvalues of `T` outside `J`
are `δ`-separated from `μ`, then `sin² θ(x, span {uⱼ : j ∈ J}) ≤ ‖(T - S) x‖² / δ²`. -/
theorem davis_kahan {S : E →ₗ[𝕜] E} {μ δ : ℝ} {x : E} (hSx : S x = (μ : 𝕜) • x)
    (hx : ‖x‖ = 1) (hδ : 0 < δ) (J : Finset (Fin n))
    (hgap : ∀ j ∉ J, δ ≤ |hT.eigenvalues hn j - μ|) :
    1 - ∑ j ∈ J, ‖inner 𝕜 (hT.eigenvectorBasis hn j) x‖ ^ 2 ≤ ‖(T - S) x‖ ^ 2 / δ ^ 2 := by
  have := sin_sq_le hn hT hδ J hgap hx
  rwa [LinearMap.sub_apply, hSx]

/-- The single-eigenvector case: if `λ_{j₀}` is the only eigenvalue of `T` within `δ` of `μ`,
then `1 - |⟪u_{j₀}, x⟫|² ≤ ‖(T - S) x‖² / δ²`. -/
theorem davis_kahan_single {S : E →ₗ[𝕜] E} {μ δ : ℝ} {x : E} (hSx : S x = (μ : 𝕜) • x)
    (hx : ‖x‖ = 1) (hδ : 0 < δ) (j₀ : Fin n)
    (hgap : ∀ j, j ≠ j₀ → δ ≤ |hT.eigenvalues hn j - μ|) :
    1 - ‖inner 𝕜 (hT.eigenvectorBasis hn j₀) x‖ ^ 2 ≤ ‖(T - S) x‖ ^ 2 / δ ^ 2 := by
  have := davis_kahan hn hT hSx hx hδ {j₀} fun j hj => hgap j (by simpa using hj)
  simpa using this

end DavisKahan
