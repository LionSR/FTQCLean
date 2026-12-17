/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The variance of averaging ensembles

An ensemble averages `B ≥ 1` predictions `f₁, …, f_B` into `f̄ = (1/B) ∑_b f_b`.

* `Ensembles.var_mean` (**Breiman's bagging/random-forest formula**): if the members have common
  variance `σ²` and pairwise correlation `ρ` (covariance `ρσ²`), the variance of their average is
  `ρσ² + (1 - ρ)σ²/B`; decorrelating the members (smaller `ρ`) reduces the variance, but only
  down to the floor `ρσ²` (`Ensembles.var_mean_ge`); for uncorrelated members it is `σ²/B`
  (`Ensembles.var_mean_indep`).

The bias side and the Krogh–Vedelsby ambiguity decomposition are in `BiasVariance`.

## References

* L. Breiman, *Random forests*, Mach. Learn. 45 (2001), 5–32.
* T. Hastie, R. Tibshirani, J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer (2009), §15.2.
-/

open Finset

namespace Ensembles

variable {B : ℕ}

/-- **Breiman's formula** for the variance of an average of equicorrelated members, stated for
any covariance function `C` with `C b b = σ²` and `C b c = ρσ²` for `b ≠ c`. -/
theorem var_mean (hB : 0 < B) {C : Fin B → Fin B → ℝ} {σ2 ρ : ℝ} (hd : ∀ b, C b b = σ2)
    (ho : ∀ b c, b ≠ c → C b c = ρ * σ2) :
    (∑ b, ∑ c, C b c) / (B : ℝ) ^ 2 = ρ * σ2 + (1 - ρ) * σ2 / B := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have hrow : ∀ b, ∑ c, C b c = σ2 + (B - 1) * (ρ * σ2) := by
    intro b
    rw [← add_sum_erase _ _ (mem_univ b), hd, sum_congr rfl fun c hc => ho b c
      (Ne.symm (ne_of_mem_erase hc)), sum_const, card_erase_of_mem (mem_univ b), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The variance of an average of nonnegatively correlated members never drops below `ρσ²`. -/
theorem var_mean_ge (hB : 0 < B) {C : Fin B → Fin B → ℝ} {σ2 ρ : ℝ} (hσ : 0 ≤ σ2)
    (hρ : ρ ≤ 1) (hd : ∀ b, C b b = σ2) (ho : ∀ b c, b ≠ c → C b c = ρ * σ2) :
    ρ * σ2 ≤ (∑ b, ∑ c, C b c) / (B : ℝ) ^ 2 := by
  rw [var_mean hB hd ho]
  have : 0 ≤ (1 - ρ) * σ2 / B := div_nonneg (mul_nonneg (by linarith) hσ) (by positivity)
  linarith

/-- Uncorrelated members: the variance drops as `σ² / B`. -/
theorem var_mean_indep (hB : 0 < B) {C : Fin B → Fin B → ℝ} {σ2 : ℝ} (hd : ∀ b, C b b = σ2)
    (ho : ∀ b c, b ≠ c → C b c = 0) :
    (∑ b, ∑ c, C b c) / (B : ℝ) ^ 2 = σ2 / B := by
  rw [var_mean hB (ρ := 0) hd fun b c h => by rw [ho b c h, zero_mul]]
  ring

end Ensembles
