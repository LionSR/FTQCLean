/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Aczél's inequality

With the Lorentzian form `⟨(a₀, a), (b₀, b)⟩ = a₀ b₀ - ∑ aᵢ bᵢ` (`lor`):

* `lor_quad`: `(a₀ t - b₀)² - ∑ (aᵢ t - bᵢ)² = ⟨a, a⟩ t² - 2 ⟨a, b⟩ t + ⟨b, b⟩`.
* `aczel` (**Aczél 1956**): if `(a₀, a)` is timelike or null (`a₀² ≥ ∑ aᵢ²`) then
  `⟨a, a⟩ ⟨b, b⟩ ≤ ⟨a, b⟩²`, the reverse Cauchy–Schwarz inequality of Minkowski space. The
  quadratic above has positive leading coefficient and is `≤ 0` at `t = b₀ / a₀`, so its
  discriminant is nonnegative.

## References

* J. Aczél, *Some general methods in the theory of functional equations in one variable*,
  Uspekhi Mat. Nauk 11 (1956).
* D. S. Mitrinović, J. E. Pečarić, A. M. Fink, *Classical and New Inequalities in Analysis*,
  Kluwer (1993), Ch. V.
-/

open Finset

namespace Aczel

variable {ι : Type*} (s : Finset ι)

/-- The Lorentzian form `⟨(a₀, a), (b₀, b)⟩ = a₀ b₀ - ∑ aᵢ bᵢ`. -/
def lor (a₀ : ℝ) (a : ι → ℝ) (b₀ : ℝ) (b : ι → ℝ) : ℝ := a₀ * b₀ - ∑ i ∈ s, a i * b i

theorem lor_quad (a₀ : ℝ) (a : ι → ℝ) (b₀ : ℝ) (b : ι → ℝ) (t : ℝ) :
    (a₀ * t - b₀) ^ 2 - ∑ i ∈ s, (a i * t - b i) ^ 2 =
      lor s a₀ a a₀ a * t ^ 2 - 2 * lor s a₀ a b₀ b * t + lor s b₀ b b₀ b := by
  unfold lor
  have : ∑ i ∈ s, (a i * t - b i) ^ 2 =
      (∑ i ∈ s, a i * a i) * t ^ 2 - 2 * (∑ i ∈ s, a i * b i) * t + ∑ i ∈ s, b i * b i := by
    rw [sum_mul, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- **Aczél's inequality** (reverse Cauchy–Schwarz for Lorentzian vectors): if
`a₀² ≥ ∑ aᵢ²` then `(a₀ b₀ - ∑ aᵢ bᵢ)² ≥ (a₀² - ∑ aᵢ²)(b₀² - ∑ bᵢ²)`. -/
theorem aczel (a₀ : ℝ) (a : ι → ℝ) (b₀ : ℝ) (b : ι → ℝ)
    (ha : ∑ i ∈ s, a i * a i ≤ a₀ * a₀) :
    lor s a₀ a a₀ a * lor s b₀ b b₀ b ≤ lor s a₀ a b₀ b ^ 2 := by
  set P := lor s a₀ a a₀ a
  set Q := lor s a₀ a b₀ b
  set R := lor s b₀ b b₀ b
  have hP : 0 ≤ P := by simp only [P, lor]; linarith
  rcases hP.lt_or_eq with hP | hP
  · have ha₀ : a₀ ≠ 0 := by
      intro h0
      have : 0 ≤ ∑ i ∈ s, a i * a i := sum_nonneg fun i _ => mul_self_nonneg _
      simp only [P, lor, h0] at hP; linarith
    have hq := lor_quad s a₀ a b₀ b (b₀ / a₀)
    rw [show a₀ * (b₀ / a₀) - b₀ = 0 by field_simp; ring] at hq
    have hneg : P * (b₀ / a₀) ^ 2 - 2 * Q * (b₀ / a₀) + R ≤ 0 := by
      rw [← hq]
      have := sum_nonneg fun i (_ : i ∈ s) => sq_nonneg (a i * (b₀ / a₀) - b i)
      nlinarith
    have key : P * (P * (b₀ / a₀) ^ 2 - 2 * Q * (b₀ / a₀) + R) =
        (P * (b₀ / a₀) - Q) ^ 2 + (P * R - Q ^ 2) := by ring
    have := mul_nonpos_of_nonneg_of_nonpos hP.le hneg
    nlinarith [sq_nonneg (P * (b₀ / a₀) - Q)]
  · rw [← hP, zero_mul]; exact sq_nonneg _

end Aczel
