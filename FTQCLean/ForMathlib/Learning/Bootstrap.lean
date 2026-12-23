/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# The bootstrap: the `0.632` rule

A bootstrap resample of `n` data points draws `n` indices uniformly with replacement: a uniformly
random map `f : Fin n → Fin n`, one of `n^n`.

* `Bootstrap.card_missing`: exactly `(n - 1)^n` resamples miss a given point, so each point is
  left out with probability `(1 - 1/n)^n` (`Bootstrap.prob_missing`).
* `Bootstrap.sum_card_range`: summed over all resamples, the number of distinct points is
  `n (n^n - (n - 1)^n)`; so the expected fraction of distinct points in a resample is
  `1 - (1 - 1/n)^n` (`Bootstrap.expected_fraction`).
* `Bootstrap.tendsto_prob_missing`, `Bootstrap.tendsto_expected_fraction` (**the `0.632`
  rule**): as `n → ∞` a point is left out with probability `→ 1/e ≈ 0.368`, and a resample
  contains a fraction `→ 1 - 1/e ≈ 0.632` of the data. The left-out points form the
  out-of-bag sample used in bagging and random forests.

## References

* B. Efron, *Bootstrap methods: another look at the jackknife*, Ann. Statist. 7 (1979), 1–26.
* B. Efron, R. Tibshirani, *Improvements on cross-validation: the .632+ bootstrap method*,
  J. Amer. Statist. Assoc. 92 (1997), 548–560.
-/

open Finset Filter Topology

namespace Bootstrap

/-- **Resamples missing a given point.** -/
theorem card_missing (n : ℕ) (i : Fin n) :
    #{f : Fin n → Fin n | ∀ k, f k ≠ i} = (n - 1) ^ n := by
  have : (univ.filter fun f : Fin n → Fin n => ∀ k, f k ≠ i) =
      Fintype.piFinset fun _ => univ.erase i := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [card_erase_of_mem]

theorem prob_missing {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (#{f : Fin n → Fin n | ∀ k, f k ≠ i} : ℝ) / (n ^ n : ℕ) = (1 - 1 / (n : ℝ)) ^ n := by
  rw [card_missing, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn, ← div_pow]
  congr 1
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  simp

/-- **Double counting distinct points.** -/
theorem sum_card_range (n : ℕ) :
    ∑ f : Fin n → Fin n, #(univ.image f) = n * (n ^ n - (n - 1) ^ n) := by
  classical
  calc ∑ f : Fin n → Fin n, #(univ.image f)
      = ∑ f : Fin n → Fin n, ∑ i : Fin n, if ∃ k, f k = i then 1 else 0 := by
        refine sum_congr rfl fun f _ => ?_
        rw [card_eq_sum_ones, ← sum_filter]
        congr 1
        ext i
        simp
    _ = ∑ i : Fin n, #{f : Fin n → Fin n | ∃ k, f k = i} := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [card_eq_sum_ones, sum_filter]
    _ = ∑ _i : Fin n, (n ^ n - (n - 1) ^ n) := by
        refine sum_congr rfl fun i _ => ?_
        have h := card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n → Fin n))) (fun f => ∃ k, f k = i)
        simp only [not_exists] at h
        rw [card_missing, card_univ, Fintype.card_fun, Fintype.card_fin] at h
        omega
    _ = n * (n ^ n - (n - 1) ^ n) := by simp

/-- **The expected fraction of distinct points** is `1 - (1 - 1/n)^n`. -/
theorem expected_fraction {n : ℕ} (hn : 0 < n) :
    (∑ f : Fin n → Fin n, (#(univ.image f) : ℝ)) / ((n ^ n : ℕ) * n) =
      1 - (1 - 1 / (n : ℝ)) ^ n := by
  have hle : (n - 1) ^ n ≤ n ^ n := Nat.pow_le_pow_left (Nat.sub_le n 1) n
  have hcast : (∑ f : Fin n → Fin n, (#(univ.image f) : ℝ)) = n * (n ^ n - (n - 1 : ℝ) ^ n) := by
    rw [← Nat.cast_sum, sum_card_range, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_sub hn]
    simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) - 1 / n = (n - 1) / n := by field_simp
  rw [hcast, Nat.cast_pow, h1, div_pow]
  have : (n : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- **A point is left out with probability tending to `1/e`.** -/
theorem tendsto_prob_missing :
    Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
  have := Real.tendsto_one_add_div_pow_exp (-1)
  simpa [sub_eq_add_neg, neg_div] using this

/-- **The `0.632` rule.** -/
theorem tendsto_expected_fraction :
    Tendsto (fun n : ℕ => 1 - (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-1))) :=
  tendsto_prob_missing.const_sub 1

end Bootstrap
