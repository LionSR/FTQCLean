/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Softmax

/-!
# The evidence lower bound and the monotonicity of EM

Let `Z` be a finite latent space and `ℓ_θ(z) = log p_θ(x, z)` the complete-data log-likelihood
of a fixed observation `x` under parameter `θ`. The log-evidence is
`L(θ) = log ∑_z p_θ(x, z) = lse(ℓ_θ)` and the posterior is `p_θ(z | x) = softmax(ℓ_θ)(z)`.

* `ExpectationMaximization.elbo_le` (**ELBO**): for every distribution `q` on `Z`,
  `ELBO(q, θ) = 𝔼_q[ℓ_θ] + H(q) ≤ L(θ)`, and `ExpectationMaximization.evidence_sub_elbo`:
  the gap is exactly `KL(q ‖ p_θ(· | x))`. The bound is tight at the posterior
  (`ExpectationMaximization.elbo_posterior`).
* `ExpectationMaximization.em_monotone` (**Dempster–Laird–Rubin**): if `θ'` does not decrease
  the `Q`-function `Q(θ' | θ) = 𝔼_{p_θ(·|x)}[ℓ_{θ'}]` (an *M-step*, exact or generalized),
  then `L(θ') ≥ L(θ)`; along any EM sequence the log-likelihood is nondecreasing
  (`ExpectationMaximization.em_seq_monotone`).

## References

* A. P. Dempster, N. M. Laird, D. B. Rubin, *Maximum likelihood from incomplete data via the
  EM algorithm*, J. R. Stat. Soc. B 39 (1977), 1–38.
* R. M. Neal, G. E. Hinton, *A view of the EM algorithm that justifies incremental, sparse, and
  other variants*, in *Learning in Graphical Models*, Springer (1998), 355–368.
-/

open Finset Real Softmax DiscreteEntropy

namespace ExpectationMaximization

variable {Z Θ : Type*} [Fintype Z] [Nonempty Z]

/-- The evidence lower bound `𝔼_q[ℓ] + H(q)`. -/
noncomputable def elbo (q ℓ : Z → ℝ) : ℝ := ∑ z, q z * ℓ z + H q

/-- **The ELBO bounds the log-evidence.** -/
theorem elbo_le {q : Z → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) (ℓ : Z → ℝ) :
    elbo q ℓ ≤ lse ℓ :=
  lse_variational ℓ hq0 hq1

/-- **The ELBO is tight at the posterior.** -/
theorem elbo_posterior (ℓ : Z → ℝ) : elbo (softmax ℓ) ℓ = lse ℓ := lse_eq_softmax ℓ

/-- **The ELBO gap is the KL divergence to the posterior.** -/
theorem evidence_sub_elbo (q : Z → ℝ) (hq1 : ∑ z, q z = 1) (ℓ : Z → ℝ) :
    lse ℓ - elbo q ℓ = ∑ z, q z * log (q z / softmax ℓ z) := by
  have : ∀ z, q z * log (q z / softmax ℓ z) = -negMulLog (q z) - q z * ℓ z + q z * lse ℓ := by
    intro z
    rcases eq_or_ne (q z) 0 with h | h
    · simp [h]
    rw [log_div h (softmax_pos ℓ z).ne', log_softmax, negMulLog]
    ring
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hq1, one_mul,
    elbo, H]
  ring

/-- The `Q`-function of EM: the expected complete-data log-likelihood under the current
posterior. -/
noncomputable def Qfun (ℓ : Θ → Z → ℝ) (θ' θ : Θ) : ℝ := ∑ z, softmax (ℓ θ) z * ℓ θ' z

/-- **EM never decreases the likelihood.** -/
theorem em_monotone (ℓ : Θ → Z → ℝ) {θ θ' : Θ} (hM : Qfun ℓ θ θ ≤ Qfun ℓ θ' θ) :
    lse (ℓ θ) ≤ lse (ℓ θ') := by
  have h1 := elbo_le (fun z => (softmax_pos (ℓ θ) z).le) (sum_softmax (ℓ θ)) (ℓ θ')
  have h2 := elbo_posterior (ℓ θ)
  simp only [elbo, Qfun] at *
  linarith

/-- **Along an EM sequence the log-likelihood is monotone.** -/
theorem em_seq_monotone (ℓ : Θ → Z → ℝ) (θ : ℕ → Θ)
    (hM : ∀ t, Qfun ℓ (θ t) (θ t) ≤ Qfun ℓ (θ (t + 1)) (θ t)) :
    Monotone fun t => lse (ℓ (θ t)) :=
  monotone_nat_of_le_succ fun t => em_monotone ℓ (hM t)

end ExpectationMaximization
