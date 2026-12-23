/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.PerformanceDifference

/-!
# The simulation lemma

Two finite discounted MDPs `M, M'` on the same state and action spaces, with the same discount
`γ`, differ in rewards and transitions. How far apart are the values of a fixed policy `π`?

* `SimulationLemma.value_sub` (**exact form**): `V^π_M - V^π_{M'}` is the value of `π` in
  `M'` for the reward `δ(s, a) = (r - r')(s, a) + γ ∑ₜ (P - P')(s, a, t) V^π_M(t)`.
* `SimulationLemma.value_sub_le`: hence if `δ ≤ ε` then `V^π_M - V^π_{M'} ≤ ε / (1 - γ)`.
* `SimulationLemma.abs_value_sub_le` (**Kearns–Singh**): if `|r - r'| ≤ ε_r`,
  `∑ₜ |P - P'| ≤ ε_P` and both value functions are bounded by `B`, then
  `|V^π_M - V^π_{M'}| ≤ (ε_r + γ ε_P B) / (1 - γ)`: an accurate model gives accurate values,
  the basis of model-based reinforcement learning.

## References

* M. Kearns, S. Singh, *Near-optimal reinforcement learning in polynomial time*, Mach. Learn.
  49 (2002), 209–232.
* A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*
  (2021), Lemma 2.2.
-/

open Finset NNReal MDP PerformanceDifference

namespace SimulationLemma

variable {S A : Type*} [Fintype S]

/-- The one-step model discrepancy, evaluated on the value of `π` in `M`. -/
noncomputable def δ (M M' : Model S A) (π : S → A) (s : S) (a : A) : ℝ :=
  M.r s a - M'.r s a + M.γ * ∑ t, (M.P s a t - M'.P s a t) * Vpi M π t

/-- **The simulation lemma, exact form.** -/
theorem value_sub (M M' : Model S A) (hγ : M.γ = M'.γ) (π : S → A) :
    Vpi (withReward M' (δ M M' π)) π = Vpi M π - Vpi M' π := by
  symm
  refine ContractingWith.fixedPoint_unique (Tπ_contracting _ π) ?_
  funext s
  have h1 := congrFun (Tπ_Vpi M π) s
  have h2 := congrFun (Tπ_Vpi M' π) s
  simp only [Tπ, Q] at h1 h2 ⊢
  simp only [withReward, δ, Pi.sub_apply]
  have e1 : ∑ t, (M.P s (π s) t - M'.P s (π s) t) * Vpi M π t =
      ∑ t, M.P s (π s) t * Vpi M π t - ∑ t, M'.P s (π s) t * Vpi M π t := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t, M'.P s (π s) t * (Vpi M π t - Vpi M' π t) =
      ∑ t, M'.P s (π s) t * Vpi M π t - ∑ t, M'.P s (π s) t * Vpi M' π t := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [e1, e2]
  rw [hγ] at h1 ⊢
  linarith

/-- **The simulation lemma, one-sided bound.** -/
theorem value_sub_le (M M' : Model S A) (hγ : M.γ = M'.γ) (π : S → A) {ε : ℝ}
    (hδ : ∀ s a, δ M M' π s a ≤ ε) (s : S) :
    Vpi M π s - Vpi M' π s ≤ ε / (1 - M'.γ) := by
  have := Vpi_le M' hδ π s
  rwa [value_sub M M' hγ π] at this

theorem δ_abs_le (M M' : Model S A) (π : S → A) {εr εP B : ℝ}
    (hr : ∀ s a, |M.r s a - M'.r s a| ≤ εr) (hP : ∀ s a, ∑ t, |M.P s a t - M'.P s a t| ≤ εP)
    (hB : ∀ t, |Vpi M π t| ≤ B) (s : S) (a : A) :
    |δ M M' π s a| ≤ εr + M.γ * (εP * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s)
  have hsum : |∑ t, (M.P s a t - M'.P s a t) * Vpi M π t| ≤ εP * B :=
    calc |∑ t, (M.P s a t - M'.P s a t) * Vpi M π t|
        ≤ ∑ t, |M.P s a t - M'.P s a t| * B := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
      _ ≤ εP * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hP s a) hB0
  rw [δ]
  calc |M.r s a - M'.r s a + M.γ * ∑ t, (M.P s a t - M'.P s a t) * Vpi M π t|
      ≤ |M.r s a - M'.r s a| + |(M.γ : ℝ) * ∑ t, (M.P s a t - M'.P s a t) * Vpi M π t| :=
        abs_add_le _ _
    _ ≤ εr + M.γ * (εP * B) := by
        rw [abs_mul, NNReal.abs_eq]
        exact add_le_add (hr s a) (mul_le_mul_of_nonneg_left hsum M.γ.property)

/-- **The simulation lemma** (Kearns–Singh). -/
theorem abs_value_sub_le (M M' : Model S A) (hγ : M.γ = M'.γ) (π : S → A) {εr εP B : ℝ}
    (hr : ∀ s a, |M.r s a - M'.r s a| ≤ εr) (hP : ∀ s a, ∑ t, |M.P s a t - M'.P s a t| ≤ εP)
    (hB : ∀ t, |Vpi M π t| ≤ B) (hB' : ∀ t, |Vpi M' π t| ≤ B) (s : S) :
    |Vpi M π s - Vpi M' π s| ≤ (εr + M.γ * (εP * B)) / (1 - M.γ) := by
  rw [abs_le]
  constructor
  · have hr' : ∀ s a, |M'.r s a - M.r s a| ≤ εr := fun s a => by rw [abs_sub_comm]; exact hr s a
    have hP' : ∀ s a, ∑ t, |M'.P s a t - M.P s a t| ≤ εP := fun s a => by
      simpa only [abs_sub_comm] using hP s a
    have := value_sub_le M' M hγ.symm π (ε := εr + M'.γ * (εP * B))
      (fun s a => (le_abs_self _).trans (δ_abs_le M' M π hr' hP' hB' s a)) s
    rw [← hγ] at this
    linarith
  · have := value_sub_le M M' hγ π (ε := εr + M.γ * (εP * B))
      (fun s a => (le_abs_self _).trans (δ_abs_le M M' π hr hP hB s a)) s
    rwa [← hγ] at this

end SimulationLemma
