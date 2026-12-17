/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MDP

/-!
# The performance difference lemma

For policies `π, π'` of a finite discounted MDP, the **advantage** of action `a` in state `s`
with respect to `π` is `A^π(s, a) = Q^π(s, a) - V^π(s)`.

* `PerformanceDifference.perf_diff` (**Kakade–Langford**): `V^{π'} - V^π` is the value of `π'`
  in the MDP whose reward is the advantage `A^π`; that is,
  `V^{π'} - V^π = ∑ₖ γᵏ P_{π'}ᵏ A^π(·, π'(·))`, the discounted accumulation of `π`'s advantage
  along trajectories of `π'`.
* `PerformanceDifference.Vpi_nonneg`, `PerformanceDifference.Vpi_le`: values of nonnegative
  (resp. `≤ ε`) rewards are nonnegative (resp. `≤ ε / (1 - γ)`).
* Hence `PerformanceDifference.improvement`: if `π'` has nonnegative advantage over `π` in every
  state then `V^π ≤ V^{π'}`, and `PerformanceDifference.diff_le`: if every advantage of `π'`
  is at most `ε` then `V^{π'} ≤ V^π + ε/(1 - γ)`.

## References

* S. Kakade, J. Langford, *Approximately optimal approximate reinforcement learning*,
  ICML (2002), Lemma 6.1.
* A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*
  (2021), Lemma 1.16.
-/

open Finset NNReal MDP

namespace PerformanceDifference

variable {S A : Type*} [Fintype S] (M : Model S A)

/-- The same MDP with a different reward. -/
def withReward (r : S → A → ℝ) : Model S A :=
  { M with r := r }

/-- The advantage `A^π(s, a) = Q^π(s, a) - V^π(s)`. -/
noncomputable def adv (π : S → A) (s : S) (a : A) : ℝ := Q M (Vpi M π) s a - Vpi M π s

/-- **The performance difference lemma.** -/
theorem perf_diff (π π' : S → A) :
    Vpi (withReward M (adv M π)) π' = Vpi M π' - Vpi M π := by
  symm
  refine ContractingWith.fixedPoint_unique (Tπ_contracting _ π') ?_
  funext s
  have h1 := congrFun (Tπ_Vpi M π') s
  simp only [Tπ, Q] at h1 ⊢
  simp only [withReward, adv, Q, Pi.sub_apply]
  have : ∑ t, M.P s (π' s) t * (Vpi M π' t - Vpi M π t) =
      ∑ t, M.P s (π' s) t * Vpi M π' t - ∑ t, M.P s (π' s) t * Vpi M π t := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [this]
  linarith

/-- Nonnegative rewards have nonnegative values. -/
theorem Vpi_nonneg {r : S → A → ℝ} (hr : ∀ s a, 0 ≤ r s a) (π : S → A) (s : S) :
    0 ≤ Vpi (withReward M r) π s := by
  set N := withReward M r
  have h := le_zero_of_le_discounted N π (fun s => -Vpi N π s) (fun s => by
    have := congrFun (Tπ_Vpi N π) s
    simp only [Tπ, Q] at this
    have hr' : 0 ≤ N.r s (π s) := hr s (π s)
    simp only [mul_neg, sum_neg_distrib]
    linarith) s
  linarith

/-- Rewards bounded by `ε` have values bounded by `ε / (1 - γ)`. -/
theorem Vpi_le {r : S → A → ℝ} {ε : ℝ} (hr : ∀ s a, r s a ≤ ε) (π : S → A) (s : S) :
    Vpi (withReward M r) π s ≤ ε / (1 - M.γ) := by
  set N := withReward M r
  have hγ : (M.γ : ℝ) < 1 := M.γ_lt_one
  have h1γ : (0 : ℝ) < 1 - M.γ := by linarith
  set c := ε / (1 - M.γ)
  have hc : ε = c - M.γ * c := by simp only [c]; field_simp
  have h := le_zero_of_le_discounted N π (fun s => Vpi N π s - c) (fun s => by
    have := congrFun (Tπ_Vpi N π) s
    simp only [Tπ, Q] at this
    have hr' : N.r s (π s) ≤ ε := hr s (π s)
    have hP : ∑ t, N.P s (π s) t * (Vpi N π t - c) = ∑ t, N.P s (π s) t * Vpi N π t - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, N.P_sum, one_mul]
    rw [hP]
    have hγN : (N.γ : ℝ) = M.γ := rfl
    rw [hγN] at this ⊢
    nlinarith) s
  linarith

/-- **Policy improvement from nonnegative advantages.** -/
theorem improvement {π π' : S → A} (h : ∀ s, 0 ≤ adv M π s (π' s)) (s : S) :
    Vpi M π s ≤ Vpi M π' s := by
  have := Vpi_nonneg M (r := fun s a => max 0 (adv M π s a)) (fun s a => le_max_left _ _) π' s
  have key : Vpi (withReward M fun s a => max 0 (adv M π s a)) π' =
      Vpi (withReward M (adv M π)) π' := by
    unfold Vpi
    congr 1
    funext V s
    simp only [Tπ, Q, withReward, max_eq_right (h s)]
  rw [key, perf_diff] at this
  simpa using this

/-- **Small advantages give small improvements.** -/
theorem diff_le {π π' : S → A} {ε : ℝ} (h : ∀ s a, adv M π s a ≤ ε) (s : S) :
    Vpi M π' s ≤ Vpi M π s + ε / (1 - M.γ) := by
  have := Vpi_le M h π' s
  rw [perf_diff] at this
  simp only [Pi.sub_apply] at this
  linarith

end PerformanceDifference
