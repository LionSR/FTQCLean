/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The representer theorem

Kernel methods fit a linear predictor `w` in a (possibly infinite-dimensional) feature space
`E` to training points `x₁, …, xₙ ∈ E`. They minimize a regularized empirical objective
`J(w) = L(⟪w, x₁⟫, …, ⟪w, xₙ⟫) + Ω(‖w‖)`.

**Theorem** (`Representer.exists_le`, Kimeldorf–Wahba 1971; Schölkopf–Herbrich–Smola 2001).
If `Ω` is nondecreasing, then for every `w` there is `w' = ∑ᵢ αᵢ xᵢ` in the span of the data with
`J(w') ≤ J(w)`. If `Ω` is strictly increasing, every minimizer of `J` is of the form
`∑ᵢ αᵢ xᵢ` (`Representer.minimizer_mem_span`). So the optimization reduces to the
`n`-dimensional coefficient vector `α`, and only the Gram matrix `⟪xᵢ, xⱼ⟫` (the kernel) is
needed.

**Proof.** Project `w` orthogonally onto the span `K` of the data. The projection has the same
inner products with every `xᵢ` and no larger norm (Pythagoras). If the norms agree, then
`w - Pw = 0`.

## References

* G. Kimeldorf and G. Wahba, *Some results on Tchebycheffian spline functions*, J. Math. Anal.
  Appl. 33 (1971).
* B. Schölkopf, R. Herbrich and A. J. Smola, *A generalized representer theorem*, COLT (2001).
-/

open Submodule

namespace Representer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E)

/-- The span of the training points. -/
abbrev dataSpan : Submodule ℝ E := span ℝ (Set.range x)

instance : (dataSpan x).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (dataSpan x) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  infer_instance

/-- The projection onto the data span keeps all inner products with the data and does not
increase the norm. -/
theorem proj_spec (w : E) :
    (dataSpan x).starProjection w ∈ dataSpan x ∧
      (∀ i, inner ℝ ((dataSpan x).starProjection w) (x i) = inner ℝ w (x i)) ∧
      ‖(dataSpan x).starProjection w‖ ≤ ‖w‖ := by
  refine ⟨starProjection_apply_mem _ w, fun i => ?_, norm_starProjection_apply_le _ w⟩
  have h := starProjection_inner_eq_zero (K := dataSpan x) w (x i)
    (subset_span ⟨i, rfl⟩)
  rw [inner_sub_left] at h
  linarith

/-- Elements of the data span are kernel expansions `∑ᵢ αᵢ xᵢ`. -/
theorem exists_coeffs {v : E} (hv : v ∈ dataSpan x) : ∃ α : Fin n → ℝ, ∑ i, α i • x i = v :=
  (mem_span_range_iff_exists_fun ℝ).1 hv

/-- **The representer theorem** (weak form): with a nondecreasing regularizer, every value of
the objective is matched or beaten by a kernel expansion `∑ᵢ αᵢ xᵢ`. -/
theorem exists_le (L : (Fin n → ℝ) → ℝ) {Ω : ℝ → ℝ} (hΩ : Monotone Ω) (w : E) :
    ∃ α : Fin n → ℝ, L (fun i => inner ℝ (∑ j, α j • x j) (x i)) + Ω ‖∑ j, α j • x j‖ ≤
      L (fun i => inner ℝ w (x i)) + Ω ‖w‖ := by
  obtain ⟨hmem, hin, hnorm⟩ := proj_spec x w
  obtain ⟨α, hα⟩ := exists_coeffs x hmem
  refine ⟨α, ?_⟩
  rw [hα]
  simp only [hin]
  linarith [hΩ hnorm]

/-- **The representer theorem** (strong form): with a strictly increasing regularizer, every
minimizer of the objective lies in the span of the data. -/
theorem minimizer_mem_span (L : (Fin n → ℝ) → ℝ) {Ω : ℝ → ℝ} (hΩ : StrictMono Ω) {w : E}
    (hw : ∀ v : E, L (fun i => inner ℝ w (x i)) + Ω ‖w‖ ≤ L (fun i => inner ℝ v (x i)) + Ω ‖v‖) :
    w ∈ dataSpan x := by
  obtain ⟨hmem, hin, hnorm⟩ := proj_spec x w
  have h := hw ((dataSpan x).starProjection w)
  simp only [hin] at h
  have heq : ‖(dataSpan x).starProjection w‖ = ‖w‖ := by
    by_contra hne
    have := hΩ (lt_of_le_of_ne hnorm hne)
    linarith
  -- Pythagoras: `‖w‖² = ‖Pw‖² + ‖w - Pw‖²`
  have horth : inner ℝ ((dataSpan x).starProjection w) (w - (dataSpan x).starProjection w) = 0 :=
    inner_right_of_mem_orthogonal hmem (sub_starProjection_mem_orthogonal (K := dataSpan x) w)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [add_sub_cancel, heq] at hpy
  have : ‖w - (dataSpan x).starProjection w‖ = 0 := by
    nlinarith [norm_nonneg (w - (dataSpan x).starProjection w)]
  rw [sub_eq_zero.1 (norm_eq_zero.1 this)]
  exact hmem

end Representer
