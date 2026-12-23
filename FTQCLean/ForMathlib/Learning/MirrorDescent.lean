/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Online mirror descent: regret `≤ D_ψ(u, x₀)/η + η/(2σ) ∑ Gₜ²`

Let `ψ : E → ℝ` be a mirror map on a real inner product space with a gradient field
`∇ψ : E → E` (no differentiability is needed: only the Bregman divergence enters), and let
`D(x, y) = ψ(x) - ψ(y) - ⟪∇ψ(y), x - y⟫` be its Bregman divergence.

A *mirror step* from `x` with loss vector `g` and step size `η` is a point `x' ∈ C` satisfying
the first-order optimality condition of `argmin_{x' ∈ C} η⟪g, x'⟫ + D(x', x)`:
`⟪η g + ∇ψ(x') - ∇ψ(x), u - x'⟫ ≥ 0` for all `u ∈ C` (`MirrorDescent.IsStep`).

* `MirrorDescent.three_point`: the three-point identity
  `⟪∇ψ(y) - ∇ψ(z), u - z⟫ = D(u, z) + D(z, y) - D(u, y)`.
* `MirrorDescent.step_le`: `η⟪g, x' - u⟫ ≤ D(u, x) - D(u, x') - D(x', x)`.

**Theorem** (`MirrorDescent.regret_le`; Nemirovski–Yudin 1983, Beck–Teboulle 2003). Suppose
`D(x, y) ≥ σ/2 · N(x - y)²` on `C` for some "norm" `N` and `⟪gₜ, v⟫ ≤ Gₜ N(v)`. Then for every
`u ∈ C`, `∑_{t<T} ⟪gₜ, xₜ - u⟫ ≤ D(u, x₀)/η + η/(2σ) ∑_{t<T} Gₜ²`.

With `ψ = ½‖·‖²` (`MirrorDescent.bregman_sq`) this is projected online gradient descent; with
negative entropy on the simplex and `N = ‖·‖₁` (Pinsker) it is the exponentiated-gradient
(Hedge) algorithm.

## References

* A. Nemirovski and D. Yudin, *Problem Complexity and Method Efficiency in Optimization*,
  Wiley (1983).
* A. Beck and M. Teboulle, *Mirror descent and nonlinear projected subgradient methods for
  convex optimization*, Oper. Res. Lett. 31 (2003).
* S. Bubeck, *Convex optimization: algorithms and complexity*, Found. Trends Mach. Learn. 8
  (2015), §4.
-/

open Finset

namespace MirrorDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Bregman divergence of `ψ` with gradient field `gψ`. -/
def bregman (ψ : E → ℝ) (gψ : E → E) (x y : E) : ℝ := ψ x - ψ y - inner ℝ (gψ y) (x - y)

/-- **The three-point identity.** -/
theorem three_point (ψ : E → ℝ) (gψ : E → E) (u y z : E) :
    inner ℝ (gψ y - gψ z) (u - z) =
      bregman ψ gψ u z + bregman ψ gψ z y - bregman ψ gψ u y := by
  simp only [bregman, inner_sub_left, inner_sub_right]
  ring

/-- For `ψ = ½‖·‖²` the Bregman divergence is `½‖x - y‖²`. -/
theorem bregman_sq (x y : E) :
    bregman (fun x => ‖x‖ ^ 2 / 2) id x y = ‖x - y‖ ^ 2 / 2 := by
  simp only [bregman, id]
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- A mirror step: the variational inequality characterizing
`argmin_{x' ∈ C} η⟪g, x'⟫ + D(x', x)`. -/
def IsStep (gψ : E → E) (C : Set E) (η : ℝ) (g x x' : E) : Prop :=
  x' ∈ C ∧ ∀ u ∈ C, 0 ≤ inner ℝ (η • g + gψ x' - gψ x) (u - x')

/-- **One mirror step.** -/
theorem step_le {ψ : E → ℝ} {gψ : E → E} {C : Set E} {η : ℝ} {g x x' : E}
    (h : IsStep gψ C η g x x') {u : E} (hu : u ∈ C) :
    η * inner ℝ g (x' - u) ≤
      bregman ψ gψ u x - bregman ψ gψ u x' - bregman ψ gψ x' x := by
  have h1 := h.2 u hu
  have h3 := three_point ψ gψ u x x'
  rw [add_sub_assoc, inner_add_left, inner_smul_left] at h1
  have h4 : inner ℝ (gψ x' - gψ x) (u - x') = -inner ℝ (gψ x - gψ x') (u - x') := by
    rw [← inner_neg_left, neg_sub]
  have h5 : inner ℝ g (x' - u) = -inner ℝ g (u - x') := by
    rw [← inner_neg_right, neg_sub]
  simp only [RCLike.conj_to_real] at h1
  rw [h5]
  linarith

/-- **Online mirror descent regret bound.** -/
theorem regret_le {ψ : E → ℝ} {gψ : E → E} {C : Set E} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (N : E → ℝ) (hNneg : ∀ v, N (-v) = N v)
    (hD : ∀ x ∈ C, ∀ y ∈ C, σ / 2 * N (x - y) ^ 2 ≤ bregman ψ gψ x y)
    (g : ℕ → E) (G : ℕ → ℝ) (hG : ∀ t v, inner ℝ (g t) v ≤ G t * N v)
    (x : ℕ → E) (hx0 : x 0 ∈ C) (hstep : ∀ t, IsStep gψ C η (g t) (x t) (x (t + 1)))
    (T : ℕ) {u : E} (hu : u ∈ C) :
    ∑ t ∈ range T, inner ℝ (g t) (x t - u) ≤
      bregman ψ gψ u (x 0) / η + η / (2 * σ) * ∑ t ∈ range T, G t ^ 2 := by
  have hxC : ∀ t, x t ∈ C := fun t => by
    cases t with
    | zero => exact hx0
    | succ t => exact (hstep t).1
  -- per-round bound
  have hround : ∀ t, η * inner ℝ (g t) (x t - u) ≤
      bregman ψ gψ u (x t) - bregman ψ gψ u (x (t + 1)) + η ^ 2 / (2 * σ) * G t ^ 2 := by
    intro t
    have h1 := step_le (ψ := ψ) (hstep t) hu
    have h2 := hD _ (hxC (t + 1)) _ (hxC t)
    have h3 := hG t (x t - x (t + 1))
    have hsplit : inner ℝ (g t) (x t - u) =
        inner ℝ (g t) (x t - x (t + 1)) + inner ℝ (g t) (x (t + 1) - u) := by
      rw [← inner_add_right]; congr 1; abel
    have hN : N (x t - x (t + 1)) = N (x (t + 1) - x t) := by
      rw [← hNneg, neg_sub]
    rw [← hN] at h2
    -- AM-GM: `η G N - σ/2 N² ≤ η² G²/(2σ)`
    have hamgm : η * (G t * N (x t - x (t + 1))) - σ / 2 * N (x t - x (t + 1)) ^ 2 ≤
        η ^ 2 / (2 * σ) * G t ^ 2 := by
      have h : 2 * σ * (η * (G t * N (x t - x (t + 1))) - σ / 2 * N (x t - x (t + 1)) ^ 2) ≤
          η ^ 2 * G t ^ 2 := by nlinarith [sq_nonneg (η * G t - σ * N (x t - x (t + 1)))]
      rw [show η ^ 2 / (2 * σ) * G t ^ 2 = η ^ 2 * G t ^ 2 / (2 * σ) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    rw [hsplit, mul_add]
    have := mul_le_mul_of_nonneg_left h3 hη.le
    nlinarith
  have htel : η * ∑ t ∈ range T, inner ℝ (g t) (x t - u) ≤
      bregman ψ gψ u (x 0) - bregman ψ gψ u (x T) +
        η ^ 2 / (2 * σ) * ∑ t ∈ range T, G t ^ 2 := by
    rw [mul_sum, mul_sum]
    have := sum_le_sum fun t (_ : t ∈ range T) => hround t
    rw [sum_add_distrib, sum_range_sub' (fun t => bregman ψ gψ u (x t))] at this
    exact this
  have hDT : 0 ≤ bregman ψ gψ u (x T) :=
    le_trans (by positivity) (hD u hu (x T) (hxC T))
  calc ∑ t ∈ range T, inner ℝ (g t) (x t - u)
      = (η * ∑ t ∈ range T, inner ℝ (g t) (x t - u)) / η := by field_simp
    _ ≤ (bregman ψ gψ u (x 0) + η ^ 2 / (2 * σ) * ∑ t ∈ range T, G t ^ 2) / η :=
        div_le_div_of_nonneg_right (by linarith) hη.le
    _ = _ := by field_simp

end MirrorDescent
