/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# A-stability of implicit time-stepping schemes

For the test equation `y' = λ y` with step `h`, a one-step method multiplies `y` by its stability
function `R(z)`, `z = h λ`. The method is **A-stable** if `|R(z)| ≤ 1` whenever `Re z ≤ 0`, so
that the discrete solution does not grow whenever the exact one does not.

Scalar statements:
* `implicitEuler_stable`: `R(z) = 1/(1 - z)` satisfies `‖R(z)‖ ≤ 1` for `Re z ≤ 0`.
* `trapezoid_stable`: `R(z) = (1 + z/2)/(1 - z/2)` satisfies `‖R(z)‖ ≤ 1` for `Re z ≤ 0`.
* `not_aStable_of_polynomial`: no nonconstant polynomial `R` (every explicit Runge–Kutta method)
  is A-stable; e.g. `explicitEuler_unstable` at `z = -3`.

Energy statements in a real inner product space, for any **dissipative** map `T`
(`⟪T y, y⟫ ≤ 0`, e.g. a discretised heat operator), without symmetry or linearity:
* `implicitEuler_contract`: if `y - h T y = z` with `h ≥ 0`, then `‖y‖ ≤ ‖z‖`;
* `crankNicolson_contract`: if `y - z = a T ((y + z))` with `a ≥ 0` (for linear `T` this is
  `y - (h/2) T y = z + (h/2) T z`), then `‖y‖ ≤ ‖z‖`.

## References

* G. Dahlquist, *A special stability problem for linear multistep methods*, BIT 3 (1963).
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, Springer (1996), §IV.3.
-/

open Complex Filter Topology

namespace AStability

/-- **Implicit Euler is A-stable.** -/
theorem implicitEuler_stable {z : ℂ} (hz : z.re ≤ 0) : ‖(1 - z)⁻¹‖ ≤ 1 := by
  have h : 1 ≤ ‖1 - z‖ := by
    have := Complex.re_le_norm (1 - z)
    simp only [sub_re, one_re] at this
    linarith
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

/-- `‖1 + w‖² - ‖1 - w‖² = 4 Re w`. -/
lemma sq_norm_one_add_sub (w : ℂ) : ‖1 + w‖ ^ 2 - ‖1 - w‖ ^ 2 = 4 * w.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, sub_re, sub_im]
  ring

/-- **The trapezoidal rule (Crank–Nicolson) is A-stable.** -/
theorem trapezoid_stable {z : ℂ} (hz : z.re ≤ 0) : ‖(1 + z / 2) / (1 - z / 2)‖ ≤ 1 := by
  have hpos : 0 < ‖1 - z / 2‖ := by
    have := Complex.re_le_norm (1 - z / 2)
    simp only [sub_re, one_re] at this
    norm_num at this
    nlinarith
  have hle : ‖1 + z / 2‖ ≤ ‖1 - z / 2‖ := by
    have h := sq_norm_one_add_sub (z / 2)
    have hre : (z / 2).re = z.re / 2 := by simp
    rw [hre] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  rw [norm_div]
  exact (div_le_one hpos).2 hle

/-- **No polynomial stability function is A-stable**: a nonconstant polynomial exceeds `1` in
modulus somewhere on the closed left half-plane (in fact on the negative real axis). -/
theorem not_aStable_of_polynomial (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, z.re ≤ 0 ∧ 1 < ‖p.eval z‖ := by
  have hz : Tendsto (fun t : ℝ => ‖((-t : ℝ) : ℂ)‖) atTop atTop := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact tendsto_abs_atTop_atTop
  have h := p.tendsto_norm_atTop hp hz
  obtain ⟨t, ht1, ht0⟩ := ((h.eventually_gt_atTop 1).and (eventually_ge_atTop 0)).exists
  exact ⟨((-t : ℝ) : ℂ), by simp [ht0], ht1⟩

/-- Explicit Euler, `R(z) = 1 + z`, is not A-stable. -/
theorem explicitEuler_unstable : ∃ z : ℂ, z.re ≤ 0 ∧ 1 < ‖1 + z‖ :=
  ⟨-3, by norm_num, by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Implicit Euler contracts for dissipative operators**: `y - h T y = z`, `h ≥ 0` and
`⟪T y, y⟫ ≤ 0` give `‖y‖ ≤ ‖z‖`. -/
theorem implicitEuler_contract (T : E → E) (hT : ∀ y, inner ℝ (T y) y ≤ 0) {h : ℝ} (hh : 0 ≤ h)
    {y z : E} (hyz : y - h • T y = z) : ‖y‖ ≤ ‖z‖ := by
  have h1 : inner ℝ z y = ‖y‖ ^ 2 - h * inner ℝ (T y) y := by
    rw [← hyz, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ z y ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
  have h4 := mul_nonpos_of_nonneg_of_nonpos hh (hT y)
  have h5 : ‖y‖ ^ 2 ≤ ‖z‖ * ‖y‖ := by linarith
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg z
  · nlinarith

/-- **Crank–Nicolson contracts for dissipative operators**: if `y - z = a T (y + z)` with
`a ≥ 0` and `⟪T x, x⟫ ≤ 0`, then `‖y‖ ≤ ‖z‖`. -/
theorem crankNicolson_contract (T : E → E) (hT : ∀ x, inner ℝ (T x) x ≤ 0) {a : ℝ} (ha : 0 ≤ a)
    {y z : E} (hyz : y - z = a • T (y + z)) : ‖y‖ ≤ ‖z‖ := by
  have h1 : ‖y‖ ^ 2 - ‖z‖ ^ 2 = inner ℝ (y - z) (y + z) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm y z]
    ring
  rw [hyz, real_inner_smul_left] at h1
  have h2 := mul_nonpos_of_nonneg_of_nonpos ha (hT (y + z))
  exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg z)).1 (by linarith)

end AStability
