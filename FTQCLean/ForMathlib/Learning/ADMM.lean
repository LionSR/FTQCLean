/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# Convergence of the alternating direction method of multipliers (ADMM)

Consider the consensus problem `minimize f x + g z subject to x = z`. Scaled-form ADMM with
penalty `ρ > 0` iterates
`x_{k+1} = argmin f(x) + (ρ/2)‖x - z_k + u_k‖²`,
`z_{k+1} = argmin g(z) + (ρ/2)‖x_{k+1} - z + u_k‖²`,
`u_{k+1} = u_k + x_{k+1} - z_{k+1}`.
The first-order optimality conditions of the two subproblems are
`-ρ (x_{k+1} - z_k + u_k) ∈ ∂f(x_{k+1})` and `ρ u_{k+1} ∈ ∂g(z_{k+1})`, and only these (with
monotonicity of `∂f`, `∂g`) are used; so everything holds for arbitrary monotone operators `A`,
`B` in place of `∂f`, `∂g` (`MonoOp.subdiff_monotone`).

A solution is a pair `(x*, u*)` with `-ρ u* ∈ A x*` and `ρ u* ∈ B x*`, i.e. `0 ∈ (A + B) x*`
with dual variable `ρ u*`.

* `ADMM.step` (**Lyapunov decrease**): with `V = ‖u - u*‖² + ‖z - x*‖²`,
  `V_{k+1} + ‖u_{k+1} - u_k‖² + ‖z_{k+1} - z_k‖² ≤ V_k`.
* `ADMM.sum_le`: `∑_{k<K} (‖r_k‖² + ‖z_{k+1} - z_k‖²) ≤ V₀`, where `r_k = x_{k+1} - z_{k+1}
  = u_{k+1} - u_k` is the primal residual; so the primal residual and the dual residual
  `ρ (z_{k+1} - z_k)` are square-summable and tend to zero.

## References

* S. Boyd, N. Parikh, E. Chu, B. Peleato, J. Eckstein, *Distributed optimization and
  statistical learning via the alternating direction method of multipliers*, Found. Trends
  Mach. Learn. 3 (2011), Appendix A.
* D. Gabay, B. Mercier, *A dual algorithm for the solution of nonlinear variational problems
  via finite element approximation*, Comput. Math. Appl. 2 (1976).
-/

open Finset MonoOp

namespace ADMM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B : E → Set E} {ρ : ℝ}

/-- **Lyapunov decrease of one ADMM step.** -/
theorem step (hA : MonoOp.Monotone A) (hB : MonoOp.Monotone B) (hρ : 0 < ρ)
    {x' z z' u u' xs us : E} (ha : -(ρ • (x' - z + u)) ∈ A x') (hb : ρ • u' ∈ B z')
    (hbprev : ρ • u ∈ B z) (hu' : u' = u + x' - z') (has : -(ρ • us) ∈ A xs)
    (hbs : ρ • us ∈ B xs) :
    ‖u' - us‖ ^ 2 + ‖z' - xs‖ ^ 2 + (‖u' - u‖ ^ 2 + ‖z' - z‖ ^ 2) ≤
      ‖u - us‖ ^ 2 + ‖z - xs‖ ^ 2 := by
  have m1 := hA x' xs _ _ ha has
  have m2 := hB z' xs _ _ hb hbs
  have m3 := hB z' z _ _ hb hbprev
  have e1 : x' - xs = (u' - u) + (z' - xs) := by rw [hu']; abel
  have e2 : -(ρ • (x' - z + u)) - -(ρ • us) = -(ρ • ((u' - us) + (z' - z))) := by
    rw [hu']; module
  have e3 : ρ • u' - ρ • us = ρ • (u' - us) := (smul_sub _ _ _).symm
  have e4 : ρ • u' - ρ • u = ρ • (u' - u) := (smul_sub _ _ _).symm
  have e5 : u - us = (u' - us) - (u' - u) := by abel
  have e6 : z - xs = (z' - xs) - (z' - z) := by abel
  rw [e1, e2] at m1
  rw [e3] at m2
  rw [e4] at m3
  rw [e5, e6]
  generalize u' - u = p at m1 m3 ⊢
  generalize z' - z = q at m1 m3 ⊢
  generalize u' - us = s at m1 m2 ⊢
  generalize z' - xs = t at m1 m2 ⊢
  rw [inner_neg_right, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right] at m1
  rw [real_inner_smul_right] at m2 m3
  rw [norm_sub_sq_real, norm_sub_sq_real]
  have m1' : inner ℝ p s + inner ℝ p q + (inner ℝ t s + inner ℝ t q) ≤ 0 := by nlinarith
  have m2' : 0 ≤ inner ℝ t s := by nlinarith
  have m3' : 0 ≤ inner ℝ q p := by nlinarith
  rw [real_inner_comm p q] at m3'
  rw [real_inner_comm s p] at m1'
  linarith

/-- The ADMM iterates on the state `(z, u)`, given update oracles `X z u` and `Z x u`. -/
def iter (X : E → E → E) (Z : E → E → E) (z₀ u₀ : E) : ℕ → E × E
  | 0 => (z₀, u₀)
  | k + 1 =>
    let zu := iter X Z z₀ u₀ k
    let x := X zu.1 zu.2
    let z := Z x zu.2
    (z, zu.2 + x - z)

/-- **Square-summable residuals.** -/
theorem sum_le (hA : MonoOp.Monotone A) (hB : MonoOp.Monotone B) (hρ : 0 < ρ)
    {X Z : E → E → E} (hX : ∀ z u, -(ρ • (X z u - z + u)) ∈ A (X z u))
    (hZ : ∀ x u, ρ • (x - Z x u + u) ∈ B (Z x u)) {z₀ u₀ xs us : E}
    (h₀ : ρ • u₀ ∈ B z₀) (has : -(ρ • us) ∈ A xs) (hbs : ρ • us ∈ B xs) (K : ℕ) :
    ∑ k ∈ range K, (‖(iter X Z z₀ u₀ (k + 1)).2 - (iter X Z z₀ u₀ k).2‖ ^ 2 +
      ‖(iter X Z z₀ u₀ (k + 1)).1 - (iter X Z z₀ u₀ k).1‖ ^ 2) ≤
      ‖u₀ - us‖ ^ 2 + ‖z₀ - xs‖ ^ 2 := by
  -- the dual inclusion `ρ u_k ∈ B z_k` is invariant
  have hinv : ∀ k, ρ • (iter X Z z₀ u₀ k).2 ∈ B (iter X Z z₀ u₀ k).1 := by
    intro k
    cases k with
    | zero => exact h₀
    | succ k =>
      have := hZ (X (iter X Z z₀ u₀ k).1 (iter X Z z₀ u₀ k).2) (iter X Z z₀ u₀ k).2
      simp only [iter]
      convert this using 2
      abel
  have hstep : ∀ k, ‖(iter X Z z₀ u₀ (k + 1)).2 - us‖ ^ 2 +
      ‖(iter X Z z₀ u₀ (k + 1)).1 - xs‖ ^ 2 +
      (‖(iter X Z z₀ u₀ (k + 1)).2 - (iter X Z z₀ u₀ k).2‖ ^ 2 +
        ‖(iter X Z z₀ u₀ (k + 1)).1 - (iter X Z z₀ u₀ k).1‖ ^ 2) ≤
      ‖(iter X Z z₀ u₀ k).2 - us‖ ^ 2 + ‖(iter X Z z₀ u₀ k).1 - xs‖ ^ 2 := by
    intro k
    exact step hA hB hρ (hX _ _) (hinv (k + 1)) (hinv k) rfl has hbs
  have key : ∀ K, ∑ k ∈ range K, (‖(iter X Z z₀ u₀ (k + 1)).2 - (iter X Z z₀ u₀ k).2‖ ^ 2 +
      ‖(iter X Z z₀ u₀ (k + 1)).1 - (iter X Z z₀ u₀ k).1‖ ^ 2) ≤
      ‖u₀ - us‖ ^ 2 + ‖z₀ - xs‖ ^ 2 -
        (‖(iter X Z z₀ u₀ K).2 - us‖ ^ 2 + ‖(iter X Z z₀ u₀ K).1 - xs‖ ^ 2) := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ]
      linarith [hstep K]
  linarith [key K, sq_nonneg ‖(iter X Z z₀ u₀ K).2 - us‖, sq_nonneg ‖(iter X Z z₀ u₀ K).1 - xs‖]

end ADMM
