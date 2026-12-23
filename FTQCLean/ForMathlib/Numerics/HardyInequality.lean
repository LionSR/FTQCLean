/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hardy's inequality (discrete, `p = 2`)

For real numbers `a₀, a₁, …` let `αₙ = (a₀ + ⋯ + aₙ)/(n + 1)` be the running averages. Then for
every `N`,

  `∑_{n < N} αₙ² ≤ 4 ∑_{n < N} aₙ²`  (`hardy`).

The constant `4 = (p/(p-1))^p` is optimal. The averaging operator is thus bounded on `ℓ²` with
norm `2`, a basic estimate for Cesàro means and for discrete Hardy-type operators.

**Proof** (Elliott). Since `aₙ = (n+1) αₙ - n α_{n-1}`, the inequality
`2 αₙ α_{n-1} ≤ αₙ² + α_{n-1}²` gives `αₙ² - 2 αₙ aₙ ≤ n α_{n-1}² - (n+1) αₙ²`
(`term_le`). Summing telescopes to `∑ αₙ² ≤ 2 ∑ αₙ aₙ`, and Cauchy–Schwarz finishes.

## References

* G. H. Hardy, *Note on a theorem of Hilbert*, Math. Z. 6 (1920).
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge (1952), §9.8.
-/

open Finset

namespace HardyInequality

/-- The running average `αₙ = (a₀ + ⋯ + aₙ)/(n + 1)`. -/
noncomputable def avg (a : ℕ → ℝ) (n : ℕ) : ℝ := (∑ k ∈ range (n + 1), a k) / (n + 1)

lemma a_eq (a : ℕ → ℝ) (n : ℕ) : a (n + 1) = (n + 2) * avg a (n + 1) - (n + 1) * avg a n := by
  simp only [avg]
  rw [sum_range_succ _ (n + 1)]
  push_cast
  field_simp
  ring

lemma a_zero (a : ℕ → ℝ) : a 0 = avg a 0 := by simp [avg]

/-- The telescoping term inequality `αₙ² - 2 αₙ aₙ ≤ n α_{n-1}² - (n+1) αₙ²`. -/
lemma term_le (a : ℕ → ℝ) (n : ℕ) :
    avg a n ^ 2 - 2 * avg a n * a n ≤
      (n : ℝ) * avg a (n - 1) ^ 2 - ((n + 1 : ℕ) : ℝ) * avg a n ^ 2 := by
  rcases n with _ | n
  · rw [← a_zero]; simp; nlinarith [sq_nonneg (a 0)]
  · rw [a_eq a n, show n + 1 - 1 = n by omega]
    push_cast
    nlinarith [sq_nonneg (avg a (n + 1) - avg a n), (n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- `∑ αₙ² ≤ 2 ∑ αₙ aₙ`. -/
lemma sum_sq_le (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, avg a n ^ 2 ≤ 2 * ∑ n ∈ range N, avg a n * a n := by
  have h := sum_le_sum fun n (_ : n ∈ range N) => term_le a n
  have htel : ∑ n ∈ range N, ((n : ℝ) * avg a (n - 1) ^ 2 - ((n + 1 : ℕ) : ℝ) * avg a n ^ 2) =
      -((N : ℝ) * avg a (N - 1) ^ 2) := by
    have := sum_range_sub' (fun n => (n : ℝ) * avg a (n - 1) ^ 2) N
    simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.add_sub_cancel] at this
    rw [← this]
  rw [htel, sum_sub_distrib] at h
  have hN : 0 ≤ (N : ℝ) * avg a (N - 1) ^ 2 := by positivity
  have : ∑ n ∈ range N, 2 * avg a n * a n = 2 * ∑ n ∈ range N, avg a n * a n := by
    rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
  rw [this] at h
  linarith

/-- **Hardy's inequality**: `∑_{n<N} αₙ² ≤ 4 ∑_{n<N} aₙ²`. -/
theorem hardy (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, avg a n ^ 2 ≤ 4 * ∑ n ∈ range N, a n ^ 2 := by
  set S := ∑ n ∈ range N, avg a n ^ 2
  set Q := ∑ n ∈ range N, a n ^ 2
  have h1 := sum_sq_le a N
  have h2 := sum_mul_sq_le_sq_mul_sq (range N) (avg a) a
  have hS : 0 ≤ S := sum_nonneg fun n _ => sq_nonneg _
  have hQ : 0 ≤ Q := sum_nonneg fun n _ => sq_nonneg _
  set P := ∑ n ∈ range N, avg a n * a n
  -- `S ≤ 2P` and `P² ≤ S Q`
  have hP : 0 ≤ P := by linarith
  have h3 : S ^ 2 ≤ 4 * (S * Q) := by nlinarith
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

end HardyInequality
