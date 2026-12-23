/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Algebra.BigOperators.Field

/-!
# Maximum likelihood for categorical data

An i.i.d. sample `x₁, …, xₙ` from a distribution `p` on a finite set `K` has log-likelihood
`ℓ(p) = ∑ᵢ log p(xᵢ)`.

* `CategoricalMLE.loglik_eq`: `ℓ(p) = ∑ₖ cₖ log pₖ` depends on the sample only through the
  counts `cₖ = #{i | xᵢ = k}`: the counts are sufficient.
* `CategoricalMLE.loglik_freq`: at the empirical frequencies `p̂ = c / n`,
  `ℓ(p̂) = -n H(p̂)`.
* `CategoricalMLE.mle` (**the MLE is the empirical distribution**): for every distribution `p`,
  `ℓ(p) ≤ ℓ(p̂)`, by Gibbs' inequality. Equivalently, maximizing likelihood is minimizing
  `KL(p̂ ‖ p)`.

## References

* R. A. Fisher, *On the mathematical foundations of theoretical statistics*,
  Phil. Trans. R. Soc. A 222 (1922), 309–368.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006), §11.1.
-/

open Finset Real DiscreteEntropy

namespace CategoricalMLE

variable {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}

/-- The log-likelihood of a sample. -/
noncomputable def loglik (x : Fin n → K) (p : K → ℝ) : ℝ := ∑ i, log (p (x i))

/-- The count of the value `k` in the sample. -/
def count (x : Fin n → K) (k : K) : ℕ := #(univ.filter fun i => x i = k)

/-- The empirical frequencies. -/
noncomputable def freq (x : Fin n → K) (k : K) : ℝ := count x k / n

theorem sum_count (x : Fin n → K) : ∑ k, (count x k : ℝ) = n := by
  have := card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simp only [card_univ, Fintype.card_fin] at this
  simp only [count]
  exact_mod_cast this.symm

omit [Fintype K] in
theorem freq_nonneg (x : Fin n → K) (k : K) : 0 ≤ freq x k := by
  rw [freq]; positivity

theorem sum_freq (hn : 0 < n) (x : Fin n → K) : ∑ k, freq x k = 1 := by
  simp only [freq, ← sum_div, sum_count]
  exact div_self (by positivity)

/-- **The counts are sufficient.** -/
theorem loglik_eq (x : Fin n → K) (p : K → ℝ) :
    loglik x p = ∑ k, (count x k : ℝ) * log (p k) := by
  rw [loglik, ← sum_fiberwise_of_maps_to (g := x) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), sum_const, nsmul_eq_mul, count]

/-- **The log-likelihood at the empirical distribution is `-n H(p̂)`.** -/
theorem loglik_freq (hn : 0 < n) (x : Fin n → K) : loglik x (freq x) = -n * H (freq x) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [loglik_eq, H, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [negMulLog, freq]
  field_simp

/-- **The maximum-likelihood estimate is the empirical distribution.** -/
theorem mle (hn : 0 < n) (x : Fin n → K) {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k ≤ 1) (hpos : ∀ k, 0 < count x k → 0 < p k) :
    loglik x p ≤ loglik x (freq x) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hg := gibbs (freq_nonneg x) (sum_freq hn x) hp0 hp1 fun k hk => hpos k (by
    rw [freq] at hk
    exact_mod_cast (div_pos_iff_of_pos_right hn').1 hk)
  rw [loglik_freq hn, loglik_eq]
  have : ∑ k, (count x k : ℝ) * log (p k) = n * ∑ k, freq x k * log (p k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [freq]
    field_simp
  rw [this]
  nlinarith

end CategoricalMLE
