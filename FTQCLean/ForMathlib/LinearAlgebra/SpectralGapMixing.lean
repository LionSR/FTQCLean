/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.RichardsonIteration

/-!
# Spectral gap and `L²` mixing

Let `T` be self-adjoint with eigenvalues `λⱼ`, and let `u ≠ 0` satisfy `T u = μ u`, where `μ` is a
simple eigenvalue: `λⱼ ≠ μ` for all `j ≠ j₀`. Let `β ≥ |λⱼ|` for all `j ≠ j₀`.

* `coord_eq_zero_of_orthogonal`: every `y ⊥ u` has vanishing `j₀`-th eigencoordinate;
* `norm_apply_le_of_orthogonal`: `‖T y‖ ≤ β ‖y‖` for `y ⊥ u`;
* `norm_pow_apply_le_of_orthogonal`: `‖Tᵗ y‖ ≤ βᵗ ‖y‖` for `y ⊥ u` (`u^⊥` is invariant);
* `mixing` (real case, `μ = 1`): writing `x̄ = (⟨u, x⟩/‖u‖²) u` for the projection onto `u`,
  `‖Tᵗ x - x̄‖ ≤ βᵗ ‖x - x̄‖`.

For the random walk `P = A/d` on a connected `d`-regular graph, `u = 𝟙`, `μ = 1` and
`β = max(λ₂, |λ_min|)/d`, this is the `L²` convergence of the walk to the uniform distribution at
rate `β` (the spectral gap `1 - β`).

## References

* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017),
  §12.2.
-/

open RCLike Module Finset CourantFischer RichardsonIteration

namespace SpectralGapMixing

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

lemma inner_eq_sum (x y : E) :
    inner 𝕜 x y = ∑ j, (starRingEnd 𝕜) (coord hn hT x j) * coord hn hT y j := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- An eigenvector of a simple eigenvalue lives on a single eigencoordinate. -/
lemma coord_eigenvector {u : E} {μ : ℝ} (hu : T u = (μ : 𝕜) • u) {j₀ : Fin n}
    (hsimple : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≠ μ) {j : Fin n} (hj : j ≠ j₀) :
    coord hn hT u j = 0 := by
  have h := coord_apply hn hT u j
  rw [hu] at h
  have h2 : coord hn hT ((μ : 𝕜) • u) j = (μ : 𝕜) * coord hn hT u j := by
    simp [coord, RCLike.real_smul_eq_coe_mul]
  rw [h2] at h
  have hne : ((hT.eigenvalues hn j : ℝ) : 𝕜) - μ ≠ 0 :=
    sub_ne_zero.2 fun h' => hsimple j hj (ofReal_injective h')
  have : (((hT.eigenvalues hn j : ℝ) : 𝕜) - μ) * coord hn hT u j = 0 := by
    rw [sub_mul, ← h]; ring
  exact (mul_eq_zero.1 this).resolve_left hne

lemma coord_eq_zero_of_orthogonal {u : E} (hu0 : u ≠ 0) {μ : ℝ} (hu : T u = (μ : 𝕜) • u)
    {j₀ : Fin n} (hsimple : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≠ μ) {y : E}
    (hy : inner 𝕜 u y = 0) : coord hn hT y j₀ = 0 := by
  have hc : ∀ j, j ≠ j₀ → coord hn hT u j = 0 := fun j hj =>
    coord_eigenvector hn hT hu hsimple hj
  have hu0' : coord hn hT u j₀ ≠ 0 := by
    intro h0
    apply hu0
    have hnorm := norm_sq_eq hn hT u
    rw [sum_eq_zero fun j _ => by
      by_cases hj : j = j₀
      · rw [hj, h0, norm_zero, sq, zero_mul]
      · rw [hc j hj, norm_zero, sq, zero_mul]] at hnorm
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hnorm)
  rw [inner_eq_sum hn hT, ← add_sum_erase _ _ (mem_univ j₀),
    sum_eq_zero fun j hj => by rw [hc j (ne_of_mem_erase hj), map_zero, zero_mul],
    add_zero] at hy
  exact (mul_eq_zero.1 hy).resolve_left (by simpa using hu0')

/-- `‖T y‖ ≤ β ‖y‖` on the orthogonal complement of a simple eigenvector. -/
theorem norm_apply_le_of_orthogonal {u : E} (hu0 : u ≠ 0) {μ : ℝ} (hu : T u = (μ : 𝕜) • u)
    {j₀ : Fin n} (hsimple : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≠ μ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ j, j ≠ j₀ → |hT.eigenvalues hn j| ≤ β) {y : E} (hy : inner 𝕜 u y = 0) :
    ‖T y‖ ≤ β * ‖y‖ := by
  refine norm_le_of_coord hn hT hβ0 fun j => ?_
  rw [coord_apply, norm_mul, norm_ofReal]
  by_cases hj : j = j₀
  · rw [hj, coord_eq_zero_of_orthogonal hn hT hu0 hu hsimple hy]
    simp
  · exact mul_le_mul_of_nonneg_right (hβ j hj) (norm_nonneg _)

omit [FiniteDimensional 𝕜 E] in
include hT in
/-- The orthogonal complement of an eigenvector is invariant. -/
lemma inner_apply_eq_zero {u : E} {μ : ℝ} (hu : T u = (μ : 𝕜) • u) {y : E}
    (hy : inner 𝕜 u y = 0) : inner 𝕜 u (T y) = 0 := by
  rw [← hT u y, hu, inner_smul_left, hy, mul_zero]

/-- `‖Tᵗ y‖ ≤ βᵗ ‖y‖` on the orthogonal complement of a simple eigenvector. -/
theorem norm_pow_apply_le_of_orthogonal {u : E} (hu0 : u ≠ 0) {μ : ℝ} (hu : T u = (μ : 𝕜) • u)
    {j₀ : Fin n} (hsimple : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≠ μ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ j, j ≠ j₀ → |hT.eigenvalues hn j| ≤ β) (t : ℕ) {y : E} (hy : inner 𝕜 u y = 0) :
    ‖(T ^ t) y‖ ≤ β ^ t * ‖y‖ := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Module.End.mul_apply]
    refine (ih (inner_apply_eq_zero hT hu hy)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_apply_le_of_orthogonal hn hT hu0 hu hsimple hβ0 hβ hy) (pow_nonneg hβ0 t)

end SpectralGapMixing

namespace SpectralGapMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (hn : finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- **`L²` mixing**: if `T u = u` with `1` a simple eigenvalue, then
`‖Tᵗ x - x̄‖ ≤ βᵗ ‖x - x̄‖`, where `x̄` is the projection of `x` onto `u`. -/
theorem mixing {u : E} (hu0 : u ≠ 0) (hu : T u = u) {j₀ : Fin n}
    (hsimple : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≠ 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ j, j ≠ j₀ → |hT.eigenvalues hn j| ≤ β) (t : ℕ) (x : E) :
    ‖(T ^ t) x - (inner ℝ u x / ‖u‖ ^ 2) • u‖ ≤ β ^ t * ‖x - (inner ℝ u x / ‖u‖ ^ 2) • u‖ := by
  set c := inner ℝ u x / ‖u‖ ^ 2
  have hu' : T u = ((1 : ℝ) : ℝ) • u := by simpa using hu
  have hfix : (T ^ t) (c • u) = c • u := by
    rw [map_smul]
    congr 1
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Module.End.mul_apply, hu, ih]
  have hperp : inner ℝ u (x - c • u) = 0 := by
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [c]
    rw [div_mul_cancel₀ _ hu2, sub_self]
  have h := norm_pow_apply_le_of_orthogonal hn hT hu0 hu' hsimple hβ0 hβ t hperp
  rwa [map_sub, hfix] at h

end SpectralGapMixing
