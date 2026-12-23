/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bias–variance decomposition

All distributions are finitely supported weight vectors summing to one.

* `BiasVariance.sum_sq_sub`: the parallel-axis identity
  `E[(a - c)²] = E[(a - E a)²] + (E a - c)²`.
* `BiasVariance.decomposition`: **bias–variance–noise decomposition** — for a learner trained on
  a random dataset `D ∼ p` predicting `f D`, and an independent noisy target `Y ∼ q`,
  `E_{D,Y}[(Y - f D)²] = Var(Y) + (E Y - E_D f D)² + Var_D(f D)`
  (irreducible noise + squared bias + variance).
* `BiasVariance.ambiguity`: **Krogh–Vedelsby ambiguity decomposition** — the squared error of a
  weighted ensemble `f̄ = ∑ wᵢ fᵢ` equals the average member error minus the ensemble's
  *ambiguity* `∑ wᵢ (fᵢ - f̄)²`; so `ensemble_le_average`: averaging never hurts.

## References

* S. Geman, E. Bienenstock, R. Doursat, *Neural networks and the bias/variance dilemma*,
  Neural Comput. 4 (1992), 1–58.
* A. Krogh, J. Vedelsby, *Neural network ensembles, cross validation, and active learning*,
  NeurIPS 7 (1995).
-/

open Finset

namespace BiasVariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean `∑ pᵢ aᵢ`. -/
def mean (p a : ι → ℝ) : ℝ := ∑ i, p i * a i

/-- The variance `∑ pᵢ (aᵢ - mean)²`. -/
def var (p a : ι → ℝ) : ℝ := ∑ i, p i * (a i - mean p a) ^ 2

theorem var_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (a : ι → ℝ) : 0 ≤ var p a :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- **The parallel-axis identity**: `E[(a - c)²] = Var(a) + (E a - c)²`. -/
theorem sum_sq_sub {p : ι → ℝ} (hp1 : ∑ i, p i = 1) (a : ι → ℝ) (c : ℝ) :
    ∑ i, p i * (a i - c) ^ 2 = var p a + (mean p a - c) ^ 2 := by
  have h : ∀ i, p i * (a i - c) ^ 2 = p i * (a i - mean p a) ^ 2 +
      (2 * (mean p a - c)) * (p i * a i) - (2 * (mean p a - c) * mean p a) * p i +
      (mean p a - c) ^ 2 * p i := fun i => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1]
  unfold var mean
  ring

/-- **The bias–variance–noise decomposition.** -/
theorem decomposition {p : ι → ℝ} {q : κ → ℝ} (hp1 : ∑ D, p D = 1) (hq1 : ∑ y, q y = 1)
    (f : ι → ℝ) (Y : κ → ℝ) :
    ∑ D, ∑ y, p D * q y * (Y y - f D) ^ 2 =
      var q Y + (mean q Y - mean p f) ^ 2 + var p f := by
  have h1 : ∀ D, ∑ y, p D * q y * (Y y - f D) ^ 2 =
      p D * (var q Y + (mean q Y - f D) ^ 2) := fun D => by
    rw [← sum_sq_sub hq1, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [h1, mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul]
  have h2 : ∑ D, p D * (mean q Y - f D) ^ 2 = var p f + (mean p f - mean q Y) ^ 2 := by
    rw [← sum_sq_sub hp1]
    exact sum_congr rfl fun D _ => by ring
  rw [h2]
  ring

/-- **The Krogh–Vedelsby ambiguity decomposition.** -/
theorem ambiguity {w : ι → ℝ} (hw1 : ∑ i, w i = 1) (f : ι → ℝ) (y : ℝ) :
    (mean w f - y) ^ 2 = ∑ i, w i * (f i - y) ^ 2 - var w f := by
  rw [sum_sq_sub hw1]
  ring

/-- An ensemble with nonnegative weights is no worse than its average member. -/
theorem ensemble_le_average {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f : ι → ℝ) (y : ℝ) : (mean w f - y) ^ 2 ≤ ∑ i, w i * (f i - y) ^ 2 := by
  rw [ambiguity hw1]
  linarith [var_nonneg hw0 f]

/-- Averaged over targets too: the ensemble's expected error is the average expected error of
its members minus the expected ambiguity. -/
theorem expected_ambiguity {w : ι → ℝ} {q : κ → ℝ} (hw1 : ∑ i, w i = 1)
    (f : ι → κ → ℝ) (Y : κ → ℝ) :
    ∑ y, q y * (∑ i, w i * f i y - Y y) ^ 2 =
      ∑ i, w i * ∑ y, q y * (f i y - Y y) ^ 2 - ∑ y, q y * var w fun i => f i y := by
  have : ∀ y, q y * (∑ i, w i * f i y - Y y) ^ 2 =
      q y * (∑ i, w i * (f i y - Y y) ^ 2) - q y * var w fun i => f i y := fun y => by
    rw [← mul_sub, ← ambiguity hw1]
    rfl
  rw [sum_congr rfl fun y _ => this y, sum_sub_distrib]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

end BiasVariance
