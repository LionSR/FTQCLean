/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Momentum: SGD with momentum is Polyak's heavy-ball method

**Momentum SGD** (the form used by deep-learning libraries) keeps a velocity:
`v_{t+1} = μ v_t + ∇f(x_t)`, `x_{t+1} = x_t - η v_{t+1}`, with `v₀ = 0`.

* `Momentum.heavy_ball`: its iterates satisfy Polyak's **heavy-ball** recursion
  `x_{t+2} = x_{t+1} - η ∇f(x_{t+1}) + μ (x_{t+1} - x_t)`, with `x₁ = x₀ - η ∇f(x₀)`.
* `Momentum.critical_closed_form` (**critical damping**): on a quadratic `f(x) = h x² / 2`
  with `η h = (1 - √μ)²`, the characteristic polynomial has the double root `r = √μ`, and
  `x_t = (x₀ + t c) r^t` with `c = x₁ / r - x₀`. Hence `|x_t| ≤ (|x₀| + t |c|) r^t`
  (`Momentum.abs_le`): convergence at rate `√μ` per step.
* `Momentum.double_root`: the general fact behind it: a sequence with
  `x_{t+2} = 2 r x_{t+1} - r² x_t` is `(A + B t) r^t`.

## References

* B. T. Polyak, *Some methods of speeding up the convergence of iteration methods*, USSR Comput.
  Math. Math. Phys. 4 (1964), 1–17.
* I. Sutskever, J. Martens, G. Dahl, G. Hinton, *On the importance of initialization and
  momentum in deep learning*, ICML (2013).
-/

namespace Momentum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One momentum step on the pair (position, velocity). -/
def step (g : E → E) (η μ : ℝ) (s : E × E) : E × E :=
  (s.1 - η • (μ • s.2 + g s.1), μ • s.2 + g s.1)

/-- The momentum iterates, started at rest. -/
def iter (g : E → E) (η μ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, 0)
  | t + 1 => step g η μ (iter g η μ x₀ t)

theorem iter_one (g : E → E) (η μ : ℝ) (x₀ : E) :
    (iter g η μ x₀ 1).1 = x₀ - η • g x₀ := by
  simp [iter, step]

/-- **Momentum SGD is the heavy-ball method.** -/
theorem heavy_ball (g : E → E) (η μ : ℝ) (x₀ : E) (t : ℕ) :
    let x := fun t => (iter g η μ x₀ t).1
    x (t + 2) = x (t + 1) - η • g (x (t + 1)) + μ • (x (t + 1) - x t) := by
  intro x
  simp only [x, iter, step]
  module

/-- **Double roots**: `x_{t+2} = 2 r x_{t+1} - r² x_t` forces `x_t = (A + B t) r^t`. -/
theorem double_root {x : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hx : ∀ t, x (t + 2) = 2 * r * x (t + 1) - r ^ 2 * x t) (t : ℕ) :
    x t = (x 0 + t * (x 1 / r - x 0)) * r ^ t := by
  set c := x 1 / r - x 0
  have key : ∀ t, x t = (x 0 + t * c) * r ^ t ∧ x (t + 1) = (x 0 + (t + 1) * c) * r ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [c]
      field_simp
      ring
    | succ t ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      rw [hx, ih.1, ih.2]
      push_cast
      ring
  exact (key t).1

/-- **Critically damped heavy ball on a quadratic.** -/
theorem critical_closed_form {h η μ : ℝ} (hμ : 0 < μ) (hcrit : η * h = (1 - Real.sqrt μ) ^ 2)
    (x₀ : ℝ) (t : ℕ) :
    let x := fun t => (iter (fun y : ℝ => h * y) η μ x₀ t).1
    x t = (x₀ + t * (x 1 / Real.sqrt μ - x₀)) * Real.sqrt μ ^ t := by
  intro x
  have hr : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hrec : ∀ t, x (t + 2) = 2 * Real.sqrt μ * x (t + 1) - Real.sqrt μ ^ 2 * x t := by
    intro t
    have := heavy_ball (fun y : ℝ => h * y) η μ x₀ t
    simp only [smul_eq_mul] at this
    simp only [x]
    rw [this, hsq]
    have : 2 * Real.sqrt μ = 1 + μ - η * h := by rw [hcrit]; linear_combination hsq
    rw [this]
    ring
  have := double_root hr hrec t
  simpa [x, iter] using this

/-- **Linear convergence at rate `√μ`.** -/
theorem abs_le {h η μ : ℝ} (hμ : 0 < μ) (hcrit : η * h = (1 - Real.sqrt μ) ^ 2) (x₀ : ℝ)
    (t : ℕ) :
    let x := fun t => (iter (fun y : ℝ => h * y) η μ x₀ t).1
    |x t| ≤ (|x₀| + t * |x 1 / Real.sqrt μ - x₀|) * Real.sqrt μ ^ t := by
  intro x
  have hx : x t = (x₀ + t * (x 1 / Real.sqrt μ - x₀)) * Real.sqrt μ ^ t :=
    critical_closed_form hμ hcrit x₀ t
  rw [hx, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg μ)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg μ) _)
  calc |x₀ + t * (x 1 / Real.sqrt μ - x₀)| ≤ |x₀| + |t * (x 1 / Real.sqrt μ - x₀)| :=
        abs_add_le _ _
    _ = |x₀| + t * |x 1 / Real.sqrt μ - x₀| := by
        rw [abs_mul, Nat.abs_cast]

end Momentum
