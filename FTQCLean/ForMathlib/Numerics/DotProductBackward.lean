/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.RelativeErrorCounters
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Backward stability of the floating-point inner product

The inner product `xᵀy = ∑ᵢ xᵢ yᵢ` is computed by rounding each product,
`pᵢ = xᵢ yᵢ (1 + εᵢ)`, and summing recursively:

`ŝ₁ = p₀`,  `ŝ_{k+1} = (ŝ_k + p_k)(1 + δ_k)`,  `|εᵢ|, |δₖ| ≤ u`.

**Theorem** (`backward`, Higham (3.4)).  If `n u < 1`, then

`ŝ_n = ∑_{i<n} xᵢ yᵢ (1 + θᵢ)` with `|θᵢ| ≤ γₙ`.

So the computed inner product is the *exact* inner product of slightly perturbed data:
`x̂ᵢ = xᵢ (1 + θᵢ)` with relative perturbations at most `γₙ`.  The algorithm is backward
stable.  The forward bound `|ŝ_n - xᵀy| ≤ γₙ ∑ |xᵢ yᵢ|` follows (`forward`).
-/

open Finset RelativeErrorCounters

namespace DotProductBackward

lemma le_gamma_one {u : ℝ} (hu1 : u < 1) : u ≤ gamma u 1 := by
  rw [gamma, Nat.cast_one, one_mul, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

/-- **Backward error of the inner product.** -/
theorem backward {u : ℝ} (hu : 0 ≤ u) (x y ε δ s : ℕ → ℝ) (hε : ∀ k, |ε k| ≤ u)
    (hδ : ∀ k, |δ k| ≤ u) (hs1 : s 1 = x 0 * y 0 * (1 + ε 0))
    (hs : ∀ k, 1 ≤ k → s (k + 1) = (s k + x k * y k * (1 + ε k)) * (1 + δ k)) (n : ℕ)
    (hn : 1 ≤ n) (hnu : (n : ℝ) * u < 1) :
    ∃ θ : ℕ → ℝ, (∀ i < n, |θ i| ≤ gamma u n) ∧ s n = ∑ i ∈ range n, x i * y i * (1 + θ i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hu1 : u < 1 := by simpa using hnu
    exact ⟨fun _ => ε 0, fun _ _ => (hε 0).trans (le_gamma_one hu1), by simp [hs1]⟩
  | succ k hk ih =>
    have hkk : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hu
    have h1k : (1 : ℝ) * u ≤ (k : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu
    have hku : (k : ℝ) * u < 1 := by linarith
    have hu1 : u < 1 := by linarith
    obtain ⟨θ, hθ, hsk⟩ := ih hku
    set θ' : ℕ → ℝ := fun i =>
      if i < k then (1 + θ i) * (1 + δ k) - 1 else (1 + ε k) * (1 + δ k) - 1
    have hδk : |(1 + δ k) - 1| ≤ gamma u 1 := by
      rw [add_sub_cancel_left]; exact (hδ k).trans (le_gamma_one hu1)
    have hεk : |(1 + ε k) - 1| ≤ gamma u 1 := by
      rw [add_sub_cancel_left]; exact (hε k).trans (le_gamma_one hu1)
    refine ⟨θ', fun i hi => ?_, ?_⟩
    · by_cases hik : i < k
      · simp only [θ', hik, ↓reduceIte]
        have h1 : |(1 + θ i) - 1| ≤ gamma u k := by rw [add_sub_cancel_left]; exact hθ i hik
        exact mul_mem hu (by exact_mod_cast hnu) h1 hδk
      · simp only [θ', hik, ↓reduceIte]
        have h2u : ((1 + 1 : ℕ) : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + 1 ≤ k + 1)) hu
        have h2 := mul_mem hu (j := 1) (k := 1) (by linarith) hεk hδk
        exact h2.trans (gamma_mono hu (by omega) (by exact_mod_cast hnu))
    · rw [hs k hk, hsk, sum_range_succ]
      simp only [θ', lt_irrefl, ↓reduceIte, add_sub_cancel]
      rw [add_mul, sum_mul]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        simp only [mem_range.1 hi, ↓reduceIte, add_sub_cancel]
        ring
      · ring

/-- **Forward error** of the inner product: `|ŝ_n - xᵀy| ≤ γₙ ∑ |xᵢ yᵢ|`. -/
theorem forward {u : ℝ} (hu : 0 ≤ u) (x y ε δ s : ℕ → ℝ) (hε : ∀ k, |ε k| ≤ u)
    (hδ : ∀ k, |δ k| ≤ u) (hs1 : s 1 = x 0 * y 0 * (1 + ε 0))
    (hs : ∀ k, 1 ≤ k → s (k + 1) = (s k + x k * y k * (1 + ε k)) * (1 + δ k)) (n : ℕ)
    (hn : 1 ≤ n) (hnu : (n : ℝ) * u < 1) :
    |s n - ∑ i ∈ range n, x i * y i| ≤ gamma u n * ∑ i ∈ range n, |x i * y i| := by
  obtain ⟨θ, hθ, hsn⟩ := backward hu x y ε δ s hε hδ hs1 hs n hn hnu
  rw [hsn, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [show x i * y i * (1 + θ i) - x i * y i = x i * y i * θ i by ring, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hθ i (mem_range.1 hi)) (abs_nonneg _)

end DotProductBackward
