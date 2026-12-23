/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The Rayleigh quotient is second-order accurate

Let `A` be a self-adjoint operator on a real inner product space with `A u = λ u`, `‖u‖ = 1`.

* `inner_sub_eq`: for every `x`, `⟨x, A x⟩ - λ ‖x‖² = ⟨x - u, (A - λ)(x - u)⟩`;
* `abs_rayleigh_sub_le` (**second-order accuracy**): for a unit vector `x`,
  `|⟨x, A x⟩ - λ| ≤ ‖A - λ I‖ · ‖x - u‖²`. An eigenvector approximation with error `ε` gives
  an eigenvalue approximation with error `O(ε²)`: the reason the Rayleigh quotient is the
  eigenvalue estimate of choice in the power method, Lanczos and Rayleigh quotient iteration;
* `rayleigh_sub_le_of_bounds`: if `m ≤ ⟨y, A y⟩/‖y‖² ≤ M` for all `y`, then
  `|⟨x, A x⟩ - λ| ≤ (M - m) ‖x - u‖²` for unit `x` (the spread of the spectrum).

## References

* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM (1998), §4.6.
-/

open RCLike

namespace RayleighQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →L[ℝ] E}

/-- The key identity `⟨x, A x⟩ - λ‖x‖² = ⟨x - u, (A - λ)(x - u)⟩`. -/
theorem inner_sub_eq (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {u : E} {μ : ℝ}
    (hu : A u = μ • u) (x : E) :
    inner ℝ x (A x) - μ * ‖x‖ ^ 2 = inner ℝ (x - u) (A (x - u) - μ • (x - u)) := by
  have h1 : inner ℝ u (A x) = μ * inner ℝ u x := by rw [← hA, hu, real_inner_smul_left]
  have h2 : inner ℝ x (A u) = μ * inner ℝ x u := by rw [hu, real_inner_smul_right]
  have h3 : inner ℝ u (A u) = μ * inner ℝ u u := by rw [hu, real_inner_smul_right]
  simp only [map_sub, inner_sub_left, inner_sub_right, real_inner_smul_right, h1, h2, h3,
    real_inner_self_eq_norm_sq, real_inner_comm u x]
  ring

/-- **Second-order accuracy of the Rayleigh quotient**. -/
theorem abs_rayleigh_sub_le (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {u : E} {μ : ℝ}
    (hu : A u = μ • u) {x : E} (hx : ‖x‖ = 1) :
    |inner ℝ x (A x) - μ| ≤ ‖A - μ • ContinuousLinearMap.id ℝ E‖ * ‖x - u‖ ^ 2 := by
  have h := inner_sub_eq hA hu x
  rw [hx, one_pow, mul_one] at h
  rw [h]
  have e : A (x - u) - μ • (x - u) = (A - μ • ContinuousLinearMap.id ℝ E) (x - u) := by simp
  rw [e]
  calc _ ≤ ‖x - u‖ * ‖(A - μ • ContinuousLinearMap.id ℝ E) (x - u)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖x - u‖ * (‖A - μ • ContinuousLinearMap.id ℝ E‖ * ‖x - u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- **Spread bound**: if every Rayleigh quotient lies in `[m, M]`, then
`|⟨x, A x⟩ - λ| ≤ (M - m) ‖x - u‖²` for unit `x`. -/
theorem rayleigh_sub_le_of_bounds (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {u : E}
    {μ m M : ℝ} (hu : A u = μ • u) (hu1 : ‖u‖ = 1)
    (hm : ∀ y, m * ‖y‖ ^ 2 ≤ inner ℝ y (A y)) (hM : ∀ y, inner ℝ y (A y) ≤ M * ‖y‖ ^ 2)
    {x : E} (hx : ‖x‖ = 1) :
    |inner ℝ x (A x) - μ| ≤ (M - m) * ‖x - u‖ ^ 2 := by
  have h := inner_sub_eq hA hu x
  rw [hx, one_pow, mul_one] at h
  have hμm : m ≤ μ := by
    have := hm u; rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1] at this
    simpa using this
  have hμM : μ ≤ M := by
    have := hM u; rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1] at this
    simpa using this
  have hq : inner ℝ (x - u) (A (x - u) - μ • (x - u)) =
      inner ℝ (x - u) (A (x - u)) - μ * ‖x - u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [h, hq, abs_le]
  have h1 := hm (x - u)
  have h2 := hM (x - u)
  have hn := sq_nonneg ‖x - u‖
  constructor <;> nlinarith

end RayleighQuadratic
