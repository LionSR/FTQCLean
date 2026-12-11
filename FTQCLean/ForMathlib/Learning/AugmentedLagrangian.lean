/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# The method of multipliers (augmented Lagrangian method)

For `minimize f x subject to A x = b` with `A : E →ₗ F` linear, the method of multipliers with
penalty `ρ > 0` alternates
`x⁺ = argmin_x f x + ⟨y, A x - b⟩ + (ρ/2)‖A x - b‖²` and `y⁺ = y + ρ (A x⁺ - b)`.
The optimality condition of the `x`-step is `-Aᵀ y⁺ ∈ ∂f(x⁺)`; only this and monotonicity of
`∂f` (or of any monotone operator `T` in its place) are used.

A KKT pair `(x*, y*)` satisfies `A x* = b` and `-Aᵀ y* ∈ T x*`.

* `AugLag.step`: `‖y⁺ - y*‖² + ρ² ‖A x⁺ - b‖² ≤ ‖y - y*‖²`; the multipliers are Fejér
  monotone and the constraint violation is controlled.
* `AugLag.sum_le`: `ρ² ∑_{k<K} ‖A x_{k+1} - b‖² ≤ ‖y₀ - y*‖²`, so the constraint residuals
  are square-summable and tend to zero.

## References

* M. R. Hestenes, *Multiplier and gradient methods*, J. Optim. Theory Appl. 4 (1969).
* M. J. D. Powell, *A method for nonlinear constraints in minimization problems*, in
  Optimization, Academic Press (1969).
* R. T. Rockafellar, *Augmented Lagrangians and applications of the proximal point algorithm
  in convex programming*, Math. Oper. Res. 1 (1976).
-/

open Finset MonoOp

namespace AugLag

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E → Set E} {A : E →ₗ[ℝ] F} {At : F →ₗ[ℝ] E} {b : F} {ρ : ℝ}

/-- **One multiplier step.** -/
theorem step (hT : MonoOp.Monotone T) (hadj : ∀ x y, inner ℝ (A x) y = inner ℝ x (At y))
    (hρ : 0 ≤ ρ) {x' xs : E} {y ys : F} (hx' : -At (y + ρ • (A x' - b)) ∈ T x')
    (hxs : -At ys ∈ T xs) (hfeas : A xs = b) :
    ‖(y + ρ • (A x' - b)) - ys‖ ^ 2 + ρ ^ 2 * ‖A x' - b‖ ^ 2 ≤ ‖y - ys‖ ^ 2 := by
  have m := hT x' xs _ _ hx' hxs
  have e : -At (y + ρ • (A x' - b)) - -At ys = At (ys - (y + ρ • (A x' - b))) := by
    rw [map_sub]; abel
  rw [e, ← hadj, map_sub, hfeas] at m
  -- `m : 0 ≤ ⟨r, y* - y⁺⟩` with `r = A x' - b`
  generalize A x' - b = r at m ⊢
  have e2 : y + ρ • r - ys = (y - ys) + ρ • r := by abel
  have e3 : ys - (y + ρ • r) = -((y - ys) + ρ • r) := by abel
  rw [e2]
  rw [e3, inner_neg_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at m
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm]
  nlinarith [sq_nonneg ρ, mul_nonneg hρ (sq_nonneg ‖r‖)]

/-- The iterates, given an `x`-update oracle `X y` (the minimiser for multiplier `y`). -/
def iter (A : E →ₗ[ℝ] F) (b : F) (ρ : ℝ) (X : F → E) (y₀ : F) : ℕ → F
  | 0 => y₀
  | k + 1 => iter A b ρ X y₀ k + ρ • (A (X (iter A b ρ X y₀ k)) - b)

/-- **Square-summable constraint residuals.** -/
theorem sum_le (hT : MonoOp.Monotone T) (hadj : ∀ x y, inner ℝ (A x) y = inner ℝ x (At y))
    (hρ : 0 ≤ ρ) {X : F → E} (hX : ∀ y, -At (y + ρ • (A (X y) - b)) ∈ T (X y)) {xs : E}
    {ys : F} (hxs : -At ys ∈ T xs) (hfeas : A xs = b) (y₀ : F) (K : ℕ) :
    ρ ^ 2 * ∑ k ∈ range K, ‖A (X (iter A b ρ X y₀ k)) - b‖ ^ 2 ≤ ‖y₀ - ys‖ ^ 2 := by
  have key : ∀ K, ρ ^ 2 * ∑ k ∈ range K, ‖A (X (iter A b ρ X y₀ k)) - b‖ ^ 2 ≤
      ‖y₀ - ys‖ ^ 2 - ‖iter A b ρ X y₀ K - ys‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ, mul_add]
      have := step hT hadj hρ (hX (iter A b ρ X y₀ K)) hxs hfeas
      have hx : iter A b ρ X y₀ (K + 1) =
          iter A b ρ X y₀ K + ρ • (A (X (iter A b ρ X y₀ K)) - b) := rfl
      rw [hx]
      linarith
  linarith [key K, sq_nonneg ‖iter A b ρ X y₀ K - ys‖]

end AugLag
