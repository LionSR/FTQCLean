/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MDP

/-!
# The linear programming formulation of discounted MDPs

A value function `V` of a finite discounted MDP is **feasible** (an upper bound in the sense of
the primal LP) if it satisfies every Bellman inequality
`V(s) ≥ r(s, a) + γ ∑ₜ P(s, a, t) V(t)` for all states `s` and actions `a`.

* `MDPLinearProgram.feasible_Vstar`: the optimal value `V*` is feasible.
* `MDPLinearProgram.Vstar_le` (**superharmonic functions dominate `V*`**): every feasible `V`
  satisfies `V ≥ V*` pointwise; more generally `Vpi_le_of_superharmonic`: any `V ≥ T_π V`
  dominates `V^π`.
* `MDPLinearProgram.lp_optimal` (**d'Epenoux–Manne**): for any state weights `μ ≥ 0`, `V*`
  minimizes `∑ₛ μ(s) V(s)` over the feasible set, and for `μ > 0` it is the unique minimizer
  (`MDPLinearProgram.lp_unique`).

## References

* F. d'Epenoux, *A probabilistic production and inventory problem*, Manage. Sci. 10 (1963).
* A. S. Manne, *Linear programming and sequential decisions*, Manage. Sci. 6 (1960), 259–267.
* M. L. Puterman, *Markov Decision Processes*, Wiley (1994), §6.9.
-/

open Finset NNReal MDP

namespace MDPLinearProgram

variable {S A : Type*} [Fintype S] (M : Model S A)

/-- `V` satisfies all Bellman inequalities. -/
def Feasible (V : S → ℝ) : Prop := ∀ s a, Q M V s a ≤ V s

/-- A function dominating its own policy evaluation dominates the policy's value. -/
theorem Vpi_le_of_superharmonic (π : S → A) {V : S → ℝ} (hV : ∀ s, Tπ M π V s ≤ V s)
    (s : S) : Vpi M π s ≤ V s := by
  have h := le_zero_of_le_discounted M π (fun s => Vpi M π s - V s) (fun s => by
    have e := congrFun (Tπ_Vpi M π) s
    have := hV s
    have := Tπ_sub M π (Vpi M π) V s
    linarith) s
  linarith

variable [Fintype A] [Nonempty A]

theorem feasible_Vstar : Feasible M (Vstar M) := fun s a => by
  have := le_sup' (Q M (Vstar M) s) (mem_univ a)
  rw [← congrFun (T_Vstar M) s]
  exact this

/-- **Feasible value functions dominate the optimal value.** -/
theorem Vstar_le {V : S → ℝ} (hV : Feasible M V) (s : S) : Vstar M s ≤ V s := by
  rw [← Vpi_greedy_Vstar M]
  exact Vpi_le_of_superharmonic M _ (fun s => hV s _) s

/-- **The optimal value solves the primal LP.** -/
theorem lp_optimal {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {V : S → ℝ} (hV : Feasible M V) :
    ∑ s, μ s * Vstar M s ≤ ∑ s, μ s * V s :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Vstar_le M hV s) (hμ s)

/-- **Uniqueness of the LP solution** for positive state weights. -/
theorem lp_unique {μ : S → ℝ} (hμ : ∀ s, 0 < μ s) {V : S → ℝ} (hV : Feasible M V)
    (hopt : ∑ s, μ s * V s ≤ ∑ s, μ s * Vstar M s) : V = Vstar M := by
  have h0 : ∑ s, μ s * (V s - Vstar M s) = 0 := by
    have := lp_optimal M (fun s => (hμ s).le) hV
    simp only [mul_sub, sum_sub_distrib]
    linarith
  have hnn : ∀ s ∈ univ, 0 ≤ μ s * (V s - Vstar M s) := fun s _ =>
    mul_nonneg (hμ s).le (sub_nonneg.2 (Vstar_le M hV s))
  funext s
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h0 s (mem_univ s)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hμ s).ne'
  · linarith

end MDPLinearProgram
