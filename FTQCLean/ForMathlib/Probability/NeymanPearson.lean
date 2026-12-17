/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Neyman–Pearson lemma

On a finite sample space `Ω`, test the null hypothesis `p₀` against the alternative `p₁`. A
(randomized) test is a function `φ : Ω → [0, 1]`, the probability of rejecting the null. Its
**size** is `∑ φ p₀` (type I error) and its **power** is `∑ φ p₁`.

A **likelihood-ratio test** with threshold `k ≥ 0` rejects when `p₁ > k p₀` and accepts when
`p₁ < k p₀` (randomizing arbitrarily on ties).

* `NeymanPearson.most_powerful`: a likelihood-ratio test is most powerful among all tests of
  no larger size.
* `NeymanPearson.eq_of_most_powerful`: any test of no larger size and at least the same power
  agrees with the likelihood-ratio test off the tie set `p₁ = k p₀`.
* `NeymanPearson.power_sub_le`: the general trade-off
  `power φ - power φ* ≤ k (size φ - size φ*)` for every test `φ`.

The proof is the pointwise inequality `(φ* - φ)(p₁ - k p₀) ≥ 0`.

## References

* J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical
  hypotheses*, Phil. Trans. R. Soc. A 231 (1933).
-/

open Finset

namespace NeymanPearson

variable {Ω : Type*} [Fintype Ω] (p₀ p₁ : Ω → ℝ)

/-- A test: a rejection probability in `[0, 1]` for each outcome. -/
def IsTest (φ : Ω → ℝ) : Prop := ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1

/-- Size (type I error) of a test. -/
def size (φ : Ω → ℝ) : ℝ := ∑ ω, φ ω * p₀ ω

/-- Power of a test. -/
def power (φ : Ω → ℝ) : ℝ := ∑ ω, φ ω * p₁ ω

/-- A likelihood-ratio test with threshold `k`. -/
def IsLRTest (k : ℝ) (φ : Ω → ℝ) : Prop :=
  IsTest φ ∧ (∀ ω, k * p₀ ω < p₁ ω → φ ω = 1) ∧ ∀ ω, p₁ ω < k * p₀ ω → φ ω = 0

variable {p₀ p₁}

omit [Fintype Ω] in
theorem pointwise {k : ℝ} {φs φ : Ω → ℝ} (hs : IsLRTest p₀ p₁ k φs) (hφ : IsTest φ) (ω : Ω) :
    0 ≤ (φs ω - φ ω) * (p₁ ω - k * p₀ ω) := by
  obtain ⟨-, h1, h0⟩ := hs
  rcases lt_trichotomy (k * p₀ ω) (p₁ ω) with h | h | h
  · rw [h1 ω h]; exact mul_nonneg (by linarith [(hφ ω).2]) (by linarith)
  · rw [h]; simp
  · rw [h0 ω h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ ω).1]) (by linarith)

/-- `power φ - power φ* ≤ k (size φ - size φ*)` for any test `φ`. -/
theorem power_sub_le {k : ℝ} {φs φ : Ω → ℝ} (hs : IsLRTest p₀ p₁ k φs) (hφ : IsTest φ) :
    power p₁ φ - power p₁ φs ≤ k * (size p₀ φ - size p₀ φs) := by
  have := sum_nonneg fun ω (_ : ω ∈ univ) => pointwise hs hφ ω
  have e : ∑ ω, (φs ω - φ ω) * (p₁ ω - k * p₀ ω) =
      (power p₁ φs - power p₁ φ) - k * (size p₀ φs - size p₀ φ) := by
    simp only [power, size, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  linarith

/-- **Neyman–Pearson lemma.** A likelihood-ratio test is most powerful at its size. -/
theorem most_powerful {k : ℝ} (hk : 0 ≤ k) {φs φ : Ω → ℝ} (hs : IsLRTest p₀ p₁ k φs)
    (hφ : IsTest φ) (hsize : size p₀ φ ≤ size p₀ φs) : power p₁ φ ≤ power p₁ φs := by
  have := power_sub_le hs hφ
  nlinarith

/-- **Uniqueness.** A test of no larger size and at least the same power agrees with the
likelihood-ratio test wherever `p₁ ≠ k p₀`. -/
theorem eq_of_most_powerful {k : ℝ} (hk : 0 ≤ k) {φs φ : Ω → ℝ} (hs : IsLRTest p₀ p₁ k φs)
    (hφ : IsTest φ) (hsize : size p₀ φ ≤ size p₀ φs) (hpow : power p₁ φs ≤ power p₁ φ)
    {ω : Ω} (hω : p₁ ω ≠ k * p₀ ω) : φ ω = φs ω := by
  have hsum : ∑ ω, (φs ω - φ ω) * (p₁ ω - k * p₀ ω) = 0 := by
    have e : ∑ ω, (φs ω - φ ω) * (p₁ ω - k * p₀ ω) =
        (power p₁ φs - power p₁ φ) - k * (size p₀ φs - size p₀ φ) := by
      simp only [power, size, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by ring
    have := sum_nonneg fun ω (_ : ω ∈ univ) => pointwise hs hφ ω
    nlinarith
  have := (sum_eq_zero_iff_of_nonneg fun ω (_ : ω ∈ univ) => pointwise hs hφ ω).1 hsum ω
    (mem_univ ω)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h) hω

/-- The deterministic likelihood-ratio test rejecting exactly when `p₁ > k p₀`. -/
noncomputable def lrTest (p₀ p₁ : Ω → ℝ) (k : ℝ) : Ω → ℝ :=
  fun ω => if k * p₀ ω < p₁ ω then 1 else 0

omit [Fintype Ω] in
theorem isLRTest_lrTest (k : ℝ) : IsLRTest p₀ p₁ k (lrTest p₀ p₁ k) := by
  refine ⟨fun ω => ?_, fun ω h => by simp [lrTest, h], fun ω h => ?_⟩
  · unfold lrTest; split_ifs <;> norm_num
  · simp [lrTest, not_lt.2 h.le]

end NeymanPearson
