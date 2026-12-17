/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# Gradient descent under the Polyak–Łojasiewicz inequality

A function `f` with gradient field `g` satisfies the **Polyak–Łojasiewicz (PL) inequality** with
constant `μ > 0` and value `m` if `2 μ (f x - m) ≤ ‖g x‖²` for every `x`. It does not require
convexity (e.g. `x² + 3 sin² x`, or over-parametrised least squares), yet it gives linear
convergence of gradient descent.

* `pl_of_strongConvex`: `μ`-strong convexity implies PL with `m = f y` for every `y`, in particular
  with `m = inf f`.
* `step_le`: for `L`-smooth `f`, one step `x ↦ x - g(x)/L` gives
  `f(x⁺) - m ≤ (1 - μ/L)(f(x) - m)`.
* `linear_convergence`: `f(x_T) - m ≤ (1 - μ/L)^T (f(x₀) - m)`.
* `mu_le_L`: PL and smoothness force `μ ≤ L` when `f` is not already minimal somewhere.

## References

* B. T. Polyak, *Gradient methods for minimizing functionals*, Zh. Vychisl. Mat. Mat. Fiz. 3
  (1963).
* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and proximal-gradient
  methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016.
-/

namespace PolyakLojasiewicz

open GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E}
  {L μ m : ℝ}

/-- The Polyak–Łojasiewicz inequality. -/
def PL (f : E → ℝ) (g : E → E) (μ m : ℝ) : Prop := ∀ x, 2 * μ * (f x - m) ≤ ‖g x‖ ^ 2

/-- **Strong convexity implies PL**: `2 μ (f x - f y) ≤ ‖g x‖²` for all `x, y`. -/
theorem pl_of_strongConvex (hμ : 0 < μ) (hs : StrongConvex1 f g μ) (y : E) : PL f g μ (f y) := by
  intro x
  have h := hs x y
  have hcs : -(‖g x‖ * ‖y - x‖) ≤ inner ℝ (g x) (y - x) := by
    have := abs_real_inner_le_norm (g x) (y - x)
    linarith [neg_abs_le (inner ℝ (g x) (y - x))]
  nlinarith [sq_nonneg (μ * ‖y - x‖ - ‖g x‖), norm_nonneg (g x), norm_nonneg (y - x)]

/-- **One step of gradient descent under PL**: `f(x⁺) - m ≤ (1 - μ/L)(f(x) - m)`. -/
theorem step_le (hL : 0 < L) (hs : Smooth1 f g L) (hpl : PL f g μ m) (x : E) :
    f (x - (1 / L) • g x) - m ≤ (1 - μ / L) * (f x - m) := by
  have h1 := descent hL hs x
  have h2 := hpl x
  have h3 : μ / L * (f x - m) ≤ ‖g x‖ ^ 2 / (2 * L) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hL (by positivity)]
    nlinarith
  linarith

/-- **Linear convergence under PL**: `f(x_T) - m ≤ (1 - μ/L)^T (f(x₀) - m)`, provided
`μ ≤ L` (which holds automatically, see `mu_le_L`). -/
theorem linear_convergence (hL : 0 < L) (hs : Smooth1 f g L) (hpl : PL f g μ m) (hμL : μ ≤ L)
    (x₀ : E) (T : ℕ) : f (iter g L x₀ T) - m ≤ (1 - μ / L) ^ T * (f x₀ - m) := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have hc : 0 ≤ 1 - μ / L := by rw [sub_nonneg, div_le_one hL]; exact hμL
    calc f (iter g L x₀ (T + 1)) - m ≤ (1 - μ / L) * (f (iter g L x₀ T) - m) :=
          step_le hL hs hpl _
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ T * (f x₀ - m)) := mul_le_mul_of_nonneg_left ih hc
      _ = (1 - μ / L) ^ (T + 1) * (f x₀ - m) := by ring

/-- **`μ ≤ L`**: if `m` is a lower bound of `f` that is not attained at `x`, then PL and
`L`-smoothness give `μ ≤ L`. -/
theorem mu_le_L (hL : 0 < L) (hs : Smooth1 f g L) (hpl : PL f g μ m) (hm : ∀ y, m ≤ f y)
    {x : E} (hx : m < f x) : μ ≤ L := by
  have h1 := descent hL hs x
  have h2 := hpl x
  have h3 := hm (x - (1 / L) • g x)
  -- `‖g‖² / (2L) ≤ f x - m` and `2 μ (f x - m) ≤ ‖g‖²`
  have h4 : ‖g x‖ ^ 2 ≤ 2 * L * (f x - m) := by
    have : ‖g x‖ ^ 2 / (2 * L) ≤ f x - m := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hpos : 0 < f x - m := by linarith
  nlinarith

end PolyakLojasiewicz
