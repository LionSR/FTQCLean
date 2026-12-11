/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.Doeblin

/-!
# Detailed balance and the Metropolis–Hastings chain

* `MetropolisHastings.stationary_of_detailedBalance`: if a stochastic matrix `P` is reversible
  with respect to `π` (`π i P i j = π j P j i`), then `π` is stationary.
* `MetropolisHastings.mh`: the Metropolis–Hastings chain with target `π > 0` and proposal `Q`:
  off the diagonal `P i j = min (Q i j) (π j Q j i / π i)`
  (`= Q i j · min(1, π j Q j i / π i Q i j)`), and the rejected mass stays at `i`.
* `MetropolisHastings.mh_stochastic`, `MetropolisHastings.mh_detailedBalance`,
  `MetropolisHastings.mh_stationary`: it is a stochastic matrix, reversible with respect to `π`,
  so `π` is its stationary distribution.

## References

* N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller, E. Teller, *Equation of state
  calculations by fast computing machines*, J. Chem. Phys. 21 (1953).
* W. K. Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
  Biometrika 57 (1970).
-/

open Finset Matrix Doeblin

namespace MetropolisHastings

variable {n : Type*} [Fintype n]

/-- `P` is reversible with respect to `π`. -/
def DetailedBalance (P : Matrix n n ℝ) (π : n → ℝ) : Prop := ∀ i j, π i * P i j = π j * P j i

/-- **Detailed balance implies stationarity.** -/
theorem stationary_of_detailedBalance {P : Matrix n n ℝ} (hP : Stochastic P) {π : n → ℝ}
    (h : DetailedBalance P π) : π ᵥ* P = π := by
  funext j
  simp only [vecMul, dotProduct]
  rw [sum_congr rfl fun i _ => h i j, ← mul_sum, hP.2 j, mul_one]

variable [DecidableEq n]

/-- The Metropolis–Hastings transition matrix. -/
noncomputable def mh (Q : Matrix n n ℝ) (π : n → ℝ) : Matrix n n ℝ := fun i j =>
  if i = j then 1 - ∑ k ∈ univ.erase i, min (Q i k) (π k * Q k i / π i)
  else min (Q i j) (π j * Q j i / π i)

variable {Q : Matrix n n ℝ} {π : n → ℝ}

lemma mh_off {i j : n} (h : i ≠ j) : mh Q π i j = min (Q i j) (π j * Q j i / π i) := by
  simp [mh, h]

theorem mh_stochastic (hQ : Stochastic Q) (hπ : ∀ i, 0 < π i) : Stochastic (mh Q π) := by
  have hoff : ∀ i k, 0 ≤ min (Q i k) (π k * Q k i / π i) := fun i k =>
    le_min (hQ.1 i k) (div_nonneg (mul_nonneg (hπ k).le (hQ.1 k i)) (hπ i).le)
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j
    · subst h
      simp only [mh, ite_true]
      have h1 : ∑ k ∈ univ.erase i, min (Q i k) (π k * Q k i / π i) ≤
          ∑ k ∈ univ.erase i, Q i k := sum_le_sum fun k _ => min_le_left _ _
      have h2 := add_sum_erase univ (Q i) (mem_univ i)
      rw [hQ.2 i] at h2
      linarith [hQ.1 i i]
    · rw [mh_off h]
      exact hoff i j
  · rw [← add_sum_erase univ _ (mem_univ i),
      sum_congr rfl fun k hk => mh_off (ne_of_mem_erase hk).symm]
    simp only [mh, ite_true]
    ring

theorem mh_detailedBalance (hπ : ∀ i, 0 < π i) : DetailedBalance (mh Q π) π := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  rw [mh_off h, mh_off (Ne.symm h)]
  have hi := hπ i
  have hj := hπ j
  rw [mul_min_of_nonneg _ _ hi.le, mul_min_of_nonneg _ _ hj.le, mul_div_cancel₀ _ hi.ne',
    mul_div_cancel₀ _ hj.ne', min_comm]

/-- **The Metropolis–Hastings chain has stationary distribution `π`.** -/
theorem mh_stationary (hQ : Stochastic Q) (hπ : ∀ i, 0 < π i) : π ᵥ* mh Q π = π :=
  stationary_of_detailedBalance (mh_stochastic hQ hπ) (mh_detailedBalance hπ)

end MetropolisHastings
