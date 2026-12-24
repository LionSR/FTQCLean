/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Max

/-!
# Finite Markov decision processes: value iteration and policy iteration

A discounted MDP (`MDP.Model`) has finitely many states `S` and actions `A`, rewards
`r s a`, transition probabilities `P s a t`, and discount `γ < 1`. Value functions live in
`S → ℝ` with the sup metric.

* `MDP.T`: the **Bellman optimality operator** `T V s = maxₐ (r s a + γ ∑ₜ P s a t V t)`;
  `MDP.Tπ π`: the policy evaluation operator of a deterministic policy `π : S → A`.
* `MDP.T_contracting`, `MDP.Tπ_contracting`: both are `γ`-contractions in the sup metric, so
  (Banach) they have unique fixed points `MDP.Vstar` and `MDP.Vpi π`.
* `MDP.value_iteration`: `dist (Tⁿ V) V* ≤ dist V (T V) γⁿ / (1 - γ)`.
* `MDP.Vpi_le_Vstar`: `V^π ≤ V*` for every policy.
* `MDP.Vpi_greedy_Vstar`: the greedy policy for `V*` is optimal, `V^{π*} = V*`
  (Bellman's principle of optimality).
* `MDP.policy_improvement`: if `π'` is greedy for `V^π` then `V^π ≤ V^{π'}`.
* `MDP.policy_iteration_stable`: if policy improvement does not change the value,
  `V^{π'} = V^π`, then `V^π = V*`.

## References

* R. Bellman, *Dynamic Programming*, 1957.
* R. A. Howard, *Dynamic Programming and Markov Processes*, 1960.
* M. L. Puterman, *Markov Decision Processes*, Wiley 1994, Ch. 6.
-/

open Finset NNReal Function

namespace MDP

/-- A finite discounted Markov decision process. -/
structure Model (S A : Type*) [Fintype S] where
  /-- Rewards. -/
  r : S → A → ℝ
  /-- Transition probabilities. -/
  P : S → A → S → ℝ
  P_nonneg : ∀ s a t, 0 ≤ P s a t
  P_sum : ∀ s a, ∑ t, P s a t = 1
  /-- Discount factor. -/
  γ : ℝ≥0
  γ_lt_one : γ < 1

variable {S A : Type*} [Fintype S] (M : Model S A)

/-- The action value `Q_V(s, a) = r s a + γ ∑ₜ P s a t V t`. -/
def Q (V : S → ℝ) (s : S) (a : A) : ℝ := M.r s a + M.γ * ∑ t, M.P s a t * V t

/-- The Bellman optimality operator. -/
noncomputable def T [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) : ℝ :=
  univ.sup' univ_nonempty (Q M V s)

/-- The policy evaluation operator of a deterministic stationary policy. -/
def Tπ (π : S → A) (V : S → ℝ) (s : S) : ℝ := Q M V s (π s)

theorem abs_expect_sub_le (V W : S → ℝ) (s : S) (a : A) :
    |∑ t, M.P s a t * V t - ∑ t, M.P s a t * W t| ≤ dist V W := by
  rw [← sum_sub_distrib]
  calc |∑ t, (M.P s a t * V t - M.P s a t * W t)|
      ≤ ∑ t, |M.P s a t * V t - M.P s a t * W t| := abs_sum_le_sum_abs _ _
    _ = ∑ t, M.P s a t * |V t - W t| := by
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (M.P_nonneg s a t)]
    _ ≤ ∑ t, M.P s a t * dist V W := by
        refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (M.P_nonneg s a t)
        rw [← Real.dist_eq]; exact dist_le_pi_dist V W t
    _ = dist V W := by rw [← sum_mul, M.P_sum, one_mul]

theorem abs_Q_sub_le (V W : S → ℝ) (s : S) (a : A) :
    |Q M V s a - Q M W s a| ≤ M.γ * dist V W := by
  have h : Q M V s a - Q M W s a =
      M.γ * (∑ t, M.P s a t * V t - ∑ t, M.P s a t * W t) := by
    simp only [Q]; ring
  rw [h, abs_mul, NNReal.abs_eq]
  exact mul_le_mul_of_nonneg_left (abs_expect_sub_le M V W s a) M.γ.property

theorem abs_sup'_sub_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) {c : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ c) : |s.sup' hs f - s.sup' hs g| ≤ c := by
  rw [abs_le]; constructor
  · have : s.sup' hs g ≤ s.sup' hs f + c := sup'_le hs g fun i hi => by
      have := (abs_le.mp (h i hi)).1
      linarith [le_sup' f hi]
    linarith
  · have : s.sup' hs f ≤ s.sup' hs g + c := sup'_le hs f fun i hi => by
      have := (abs_le.mp (h i hi)).2
      linarith [le_sup' g hi]
    linarith

/-- The Bellman optimality operator is a `γ`-contraction. -/
theorem T_contracting [Fintype A] [Nonempty A] : ContractingWith M.γ (T M) := by
  refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
  rw [Real.dist_eq]
  exact abs_sup'_sub_le _ _ _ fun a _ => abs_Q_sub_le M V W s a

/-- Policy evaluation is a `γ`-contraction. -/
theorem Tπ_contracting (π : S → A) : ContractingWith M.γ (Tπ M π) := by
  refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
  rw [Real.dist_eq]
  exact abs_Q_sub_le M V W s (π s)

/-- The optimal value function: the unique fixed point of `T`. -/
noncomputable def Vstar [Fintype A] [Nonempty A] : S → ℝ :=
  ContractingWith.fixedPoint (T M) (T_contracting M)

/-- The value of a policy: the unique fixed point of `Tπ π`. -/
noncomputable def Vpi (π : S → A) : S → ℝ :=
  ContractingWith.fixedPoint (Tπ M π) (Tπ_contracting M π)

theorem T_Vstar [Fintype A] [Nonempty A] : T M (Vstar M) = Vstar M :=
  (T_contracting M).fixedPoint_isFixedPt

theorem Tπ_Vpi (π : S → A) : Tπ M π (Vpi M π) = Vpi M π :=
  (Tπ_contracting M π).fixedPoint_isFixedPt

/-- **Value iteration** converges geometrically. -/
theorem value_iteration [Fintype A] [Nonempty A] (V : S → ℝ) (n : ℕ) :
    dist ((T M)^[n] V) (Vstar M) ≤ dist V (T M V) * (M.γ : ℝ) ^ n / (1 - M.γ) :=
  (T_contracting M).apriori_dist_iterate_fixedPoint_le V n

theorem Tπ_le_T [Fintype A] [Nonempty A] (π : S → A) (V : S → ℝ) (s : S) :
    Tπ M π V s ≤ T M V s :=
  le_sup' (Q M V s) (mem_univ (π s))

theorem Tπ_sub (π : S → A) (V W : S → ℝ) (s : S) :
    Tπ M π V s - Tπ M π W s = M.γ * ∑ t, M.P s (π s) t * (V t - W t) := by
  simp only [Tπ, Q, mul_sub, sum_sub_distrib]; ring

/-- A vector dominated by its own `γ`-discounted average is nonpositive. -/
theorem le_zero_of_le_discounted (π : S → A) (D : S → ℝ)
    (h : ∀ s, D s ≤ M.γ * ∑ t, M.P s (π s) t * D t) (s : S) : D s ≤ 0 := by
  by_contra hs
  push Not at hs
  have : Nonempty S := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_max D
  have hpos : 0 < D m := hs.trans_le (hm s)
  have h1 : ∑ t, M.P m (π m) t * D t ≤ D m :=
    calc ∑ t, M.P m (π m) t * D t ≤ ∑ t, M.P m (π m) t * D m :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hm t) (M.P_nonneg _ _ _)
      _ = D m := by rw [← sum_mul, M.P_sum, one_mul]
  have hγ : (M.γ : ℝ) < 1 := M.γ_lt_one
  have h3 : (M.γ : ℝ) * ∑ t, M.P m (π m) t * D t ≤ M.γ * D m :=
    mul_le_mul_of_nonneg_left h1 M.γ.property
  have h4 : (M.γ : ℝ) * D m < 1 * D m := mul_lt_mul_of_pos_right hγ hpos
  linarith [h m]

/-- Every policy is dominated by the optimal value: `V^π ≤ V*`. -/
theorem Vpi_le_Vstar [Fintype A] [Nonempty A] (π : S → A) (s : S) :
    Vpi M π s ≤ Vstar M s := by
  have := le_zero_of_le_discounted M π (fun s => Vpi M π s - Vstar M s) (fun s => by
    have h := Tπ_le_T M π (Vstar M) s
    rw [← Tπ_sub]
    nth_rw 1 [← Tπ_Vpi M π]
    nth_rw 1 [← T_Vstar M]
    linarith) s
  linarith

/-- A greedy policy for `V`. -/
noncomputable def greedy [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) : A :=
  (exists_max_image univ (Q M V s) univ_nonempty).choose

theorem Tπ_greedy [Fintype A] [Nonempty A] (V : S → ℝ) : Tπ M (greedy M V) V = T M V := by
  funext s
  refine le_antisymm (Tπ_le_T M _ V s) (sup'_le _ _ fun a _ => ?_)
  exact (exists_max_image univ (Q M V s) univ_nonempty).choose_spec.2 a (mem_univ a)

/-- **Principle of optimality**: the greedy policy for `V*` is optimal. -/
theorem Vpi_greedy_Vstar [Fintype A] [Nonempty A] : Vpi M (greedy M (Vstar M)) = Vstar M := by
  symm
  refine (Tπ_contracting M _).fixedPoint_unique ?_
  change Tπ M (greedy M (Vstar M)) (Vstar M) = Vstar M
  rw [Tπ_greedy, T_Vstar]

/-- **Policy improvement theorem**. -/
theorem policy_improvement [Fintype A] [Nonempty A] (π : S → A) (s : S) :
    Vpi M π s ≤ Vpi M (greedy M (Vpi M π)) s := by
  have := le_zero_of_le_discounted M (greedy M (Vpi M π))
    (fun s => Vpi M π s - Vpi M (greedy M (Vpi M π)) s) (fun s => by
      have e1 : Vpi M π s = Tπ M π (Vpi M π) s := by rw [Tπ_Vpi]
      have e2 : Vpi M (greedy M (Vpi M π)) s =
          Tπ M (greedy M (Vpi M π)) (Vpi M (greedy M (Vpi M π))) s := by rw [Tπ_Vpi]
      have h := Tπ_le_T M π (Vpi M π) s
      rw [← Tπ_greedy M (Vpi M π)] at h
      rw [← Tπ_sub]
      linarith) s
  linarith

/-- **Policy iteration stops at the optimum**: if improving `π` greedily does not change its
value, then `π` is optimal. -/
theorem policy_iteration_stable [Fintype A] [Nonempty A] (π : S → A)
    (h : Vpi M (greedy M (Vpi M π)) = Vpi M π) :
    Vpi M π = Vstar M := by
  refine (T_contracting M).fixedPoint_unique ?_
  change T M (Vpi M π) = Vpi M π
  calc T M (Vpi M π) = Tπ M (greedy M (Vpi M π)) (Vpi M π) := (Tπ_greedy M _).symm
    _ = Tπ M (greedy M (Vpi M π)) (Vpi M (greedy M (Vpi M π))) := by rw [h]
    _ = Vpi M (greedy M (Vpi M π)) := Tπ_Vpi M _
    _ = Vpi M π := h

end MDP
