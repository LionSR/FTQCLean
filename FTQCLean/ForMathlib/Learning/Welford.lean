/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Welford's online algorithm for the mean and variance

Welford's one-pass algorithm keeps a count `k`, a running mean `μ` and the running sum of
squared deviations `M₂`. On a new observation `x` it updates
`k ← k + 1`, `μ' = μ + (x - μ) / k`, `M₂ ← M₂ + (x - μ)(x - μ')`.

* `Welford.run_mean`, `Welford.run_m2` (**correctness**): after reading `x₀, …, x_{n-1}`, the
  state holds the exact mean `(∑ xᵢ) / n` and `M₂ = ∑ (xᵢ - x̄)²`, so `M₂ / (n - 1)` is the
  sample variance. The update never forms `∑ xᵢ²`, which is what makes it numerically stable.
* `Welford.sum_sq_shift`: the parallel-axis identity `∑ (xᵢ - c)² = ∑ (xᵢ - x̄)² + n (x̄ - c)²`.
* `Welford.merge` (**Chan–Golub–LeVeque**): two batches with sizes `m, k`, means `μₐ, μ_b` and
  sums of squares `M₂ₐ, M₂_b` combine to `M₂ = M₂ₐ + M₂_b + (μ_b - μₐ)² m k / (m + k)` about the
  pooled mean; this is the basis of parallel and streaming variance computation.

## References

* B. P. Welford, *Note on a method for calculating corrected sums of squares and products*,
  Technometrics 4 (1962), 419–420.
* T. F. Chan, G. H. Golub, R. J. LeVeque, *Algorithms for computing the sample variance:
  analysis and recommendations*, Amer. Statist. 37 (1983), 242–247.
-/

open Finset

namespace Welford

/-- The state of the algorithm: count, running mean, running sum of squared deviations. -/
structure State where
  k : ℕ
  mean : ℝ
  m2 : ℝ

/-- One update with the observation `x`. -/
noncomputable def step (s : State) (x : ℝ) : State :=
  let μ := s.mean + (x - s.mean) / (s.k + 1)
  ⟨s.k + 1, μ, s.m2 + (x - s.mean) * (x - μ)⟩

/-- The state after reading `x 0, …, x (n - 1)`. -/
noncomputable def run (x : ℕ → ℝ) : ℕ → State
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => step (run x n) (x n)

/-- The batch mean of the first `n` observations. -/
noncomputable def mean (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, x i) / n

/-- **The parallel-axis identity.** -/
theorem sum_sq_shift {ι : Type*} (s : Finset ι) (x : ι → ℝ) (μ c : ℝ)
    (hμ : #s * μ = ∑ i ∈ s, x i) :
    ∑ i ∈ s, (x i - c) ^ 2 = ∑ i ∈ s, (x i - μ) ^ 2 + #s * (μ - c) ^ 2 := by
  have : ∀ i, (x i - c) ^ 2 = (x i - μ) ^ 2 + (μ - c) ^ 2 + 2 * (μ - c) * (x i - μ) :=
    fun i => by ring
  simp only [this, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_sub_distrib, ← hμ]
  ring

theorem card_mul_mean (x : ℕ → ℝ) (n : ℕ) : (#(range n) : ℝ) * mean x n = ∑ i ∈ range n, x i := by
  rw [card_range, mean]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · field_simp

theorem run_k (x : ℕ → ℝ) (n : ℕ) : (run x n).k = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, step, ih]

/-- **Welford's mean is exact.** -/
theorem run_mean (x : ℕ → ℝ) (n : ℕ) : (run x n).mean = mean x n := by
  induction n with
  | zero => simp [run, mean]
  | succ n ih =>
    simp only [run, step, run_k, ih]
    rw [show mean x (n + 1) = (∑ i ∈ range (n + 1), x i) / ((n : ℝ) + 1) by simp [mean],
      sum_range_succ, mean]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring

/-- **Welford's sum of squares is exact.** -/
theorem run_m2 (x : ℕ → ℝ) (n : ℕ) :
    (run x n).m2 = ∑ i ∈ range n, (x i - mean x n) ^ 2 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hm := run_mean x (n + 1)
    simp only [run] at hm
    simp only [run, step, run_k, run_mean, ih] at hm ⊢
    set μ := mean x n
    set μ' := mean x (n + 1)
    have hμ' : μ' = μ + (x n - μ) / (n + 1) := hm.symm
    rw [sum_range_succ, sum_sq_shift (range n) x μ μ' (card_mul_mean x n), card_range, hμ']
    field_simp
    ring

/-- **Merging two batches** (Chan–Golub–LeVeque). -/
theorem merge {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (μa μb : ℝ) (ha : #s * μa = ∑ i ∈ s, a i) (hb : #t * μb = ∑ j ∈ t, b j)
    (hst : 0 < #s + #t) :
    let μ := (#s * μa + #t * μb) / (#s + #t)
    ∑ i ∈ s, (a i - μ) ^ 2 + ∑ j ∈ t, (b j - μ) ^ 2 =
      ∑ i ∈ s, (a i - μa) ^ 2 + ∑ j ∈ t, (b j - μb) ^ 2 +
        (μb - μa) ^ 2 * #s * #t / (#s + #t) := by
  intro μ
  rw [sum_sq_shift s a μa μ ha, sum_sq_shift t b μb μ hb]
  have hpos : (0 : ℝ) < #s + #t := by exact_mod_cast hst
  simp only [μ]
  field_simp
  ring

end Welford
