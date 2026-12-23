/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MDP

/-!
# The loss of greedy policies (Singh–Yee)

In a finite discounted MDP, approximate dynamic programming produces an approximation `V` of
the optimal value `V*` and then acts greedily with respect to `V`. How good is that policy?

* `GreedyLoss.abs_T_sub_le`: the Bellman optimality operator is a pointwise
  `γ`-contraction.
* `GreedyLoss.greedy_loss` (**Singh–Yee**): if `‖V - V*‖∞ ≤ ε`, then the greedy policy `π`
  for `V` satisfies `V*(s) - V^π(s) ≤ 2γε / (1 - γ)` in every state.

## References

* S. P. Singh, R. C. Yee, *An upper bound on the loss from approximate optimal-value
  functions*, Mach. Learn. 16 (1994), 227–233.
* D. P. Bertsekas, J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena (1996), Prop. 6.1.
-/

open Finset NNReal MDP

namespace GreedyLoss

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : Model S A)

theorem abs_T_sub_le (V W : S → ℝ) (s : S) : |T M V s - T M W s| ≤ M.γ * dist V W :=
  abs_sup'_sub_le _ _ _ fun a _ => abs_Q_sub_le M V W s a

/-- **The Singh–Yee bound on the loss of a greedy policy.** -/
theorem greedy_loss {V : S → ℝ} {ε : ℝ} (hV : dist V (Vstar M) ≤ ε) (s : S) :
    Vstar M s - Vpi M (greedy M V) s ≤ 2 * M.γ * ε / (1 - M.γ) := by
  set π := greedy M V
  have hγ : (M.γ : ℝ) < 1 := M.γ_lt_one
  have h1γ : (0 : ℝ) < 1 - M.γ := by linarith
  set c := 2 * M.γ * ε / (1 - M.γ)
  have hc : c - M.γ * c = 2 * M.γ * ε := by simp only [c]; field_simp
  have hstep : ∀ s, Vstar M s - Vpi M π s ≤
      2 * M.γ * ε + M.γ * ∑ t, M.P s (π s) t * (Vstar M t - Vpi M π t) := by
    intro s
    have e1 : Vstar M s = T M (Vstar M) s := (congrFun (T_Vstar M) s).symm
    have e2 : Vpi M π s = Tπ M π (Vpi M π) s := (congrFun (Tπ_Vpi M π) s).symm
    have e3 : T M V s = Tπ M π V s := (congrFun (Tπ_greedy M V) s).symm
    have a1 := (abs_le.1 (abs_T_sub_le M (Vstar M) V s)).2
    have a2 := (abs_le.1 (abs_Q_sub_le M V (Vstar M) s (π s))).2
    have a3 := Tπ_sub M π (Vstar M) (Vpi M π) s
    have hd : dist (Vstar M) V ≤ ε := by rw [dist_comm]; exact hV
    have hγ0 : (0 : ℝ) ≤ M.γ := M.γ.property
    have b1 : (M.γ : ℝ) * dist (Vstar M) V ≤ M.γ * ε := mul_le_mul_of_nonneg_left hd hγ0
    have b2 : (M.γ : ℝ) * dist V (Vstar M) ≤ M.γ * ε := mul_le_mul_of_nonneg_left hV hγ0
    simp only [Tπ] at e2 e3 a3
    linarith
  have h := le_zero_of_le_discounted M π (fun s => Vstar M s - Vpi M π s - c) (fun s => by
    have hP : ∑ t, M.P s (π s) t * (Vstar M t - Vpi M π t - c) =
        ∑ t, M.P s (π s) t * (Vstar M t - Vpi M π t) - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, M.P_sum, one_mul]
    rw [hP]
    have := hstep s
    nlinarith) s
  linarith

end GreedyLoss
