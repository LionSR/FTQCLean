/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Softmax
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The policy-gradient theorem for softmax bandit policies

A softmax policy with logits `θ` over finitely many actions plays `π_θ = softmax θ`; its expected
reward is `J θ = ∑ₐ π_θ(a) r(a)`.

* `PolicyGradient.hasDerivAt_J` (**policy-gradient theorem**): the derivative of `J` along a
  logit direction `v` is the covariance `Cov_π(r, v) = E_π[r v] - E_π[r] E_π[v]`.
* `PolicyGradient.reinforce` (**REINFORCE / score function**): the derivative of `log π(a)` in
  direction `v` is `v a - E_π v` (`PolicyGradient.hasDerivAt_log_softmax`), and
  `E_{a∼π}[r(a) · (v a - E_π v)]` equals the policy gradient, so the sampled score-function
  estimator is unbiased.
* `PolicyGradient.baseline`: subtracting any constant baseline `b` from the reward leaves the
  estimator unbiased.

## References

* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist
  reinforcement learning*, Mach. Learn. 8 (1992), 229–256.
* R. S. Sutton, D. McAllester, S. Singh, Y. Mansour, *Policy gradient methods for
  reinforcement learning with function approximation*, NeurIPS 12 (1999).
-/

open Finset Real Softmax

namespace PolicyGradient

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Expectation under the policy `softmax θ`. -/
noncomputable def Eπ (θ f : A → ℝ) : ℝ := ∑ a, softmax θ a * f a

/-- The expected reward of the softmax policy. -/
noncomputable def J (r θ : A → ℝ) : ℝ := Eπ θ r

/-- **The policy-gradient theorem**: `d/dt J (θ + t v) |_{t=0} = E_π[r v] - E_π[r] E_π[v]`. -/
theorem hasDerivAt_J (r θ v : A → ℝ) :
    HasDerivAt (fun t => J r fun a => θ a + t * v a)
      (Eπ θ (fun a => r a * v a) - Eπ θ r * Eπ θ v) 0 := by
  have hN : HasDerivAt (fun t => ∑ a, r a * exp (θ a + t * v a))
      (∑ a, r a * (exp (θ a) * v a)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (θ a)).exp).const_mul (r a)
    simpa using h
  have hZ : HasDerivAt (fun t => ∑ a, exp (θ a + t * v a)) (∑ a, exp (θ a) * v a) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (θ a)).exp
    simpa using h
  have hZ0 : (fun t => ∑ a, exp (θ a + t * v a)) 0 ≠ 0 := by
    simpa using (sum_exp_pos θ).ne'
  have h := hN.div hZ hZ0
  have hfun : (fun t => J r fun a => θ a + t * v a) =
      fun t => (∑ a, r a * exp (θ a + t * v a)) / ∑ a, exp (θ a + t * v a) := by
    funext t
    simp only [J, Eπ, softmax_apply, sum_div]
    exact sum_congr rfl fun a _ => by ring
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero, Eπ, softmax_apply]
  have hZpos := (sum_exp_pos θ).ne'
  simp only [← sum_div, div_mul_eq_mul_div]
  field_simp
  have e1 : ∑ x, r x * exp (θ x) * v x = ∑ x, exp (θ x) * r x * v x :=
    sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x, r x * exp (θ x) = ∑ x, exp (θ x) * r x := sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  ring

/-- The score function: `d/dt log π_{θ + t v}(a) |_{t=0} = v a - E_π v`. -/
theorem hasDerivAt_log_softmax (θ v : A → ℝ) (a : A) :
    HasDerivAt (fun t => log (softmax (fun b => θ b + t * v b) a)) (v a - Eπ θ v) 0 := by
  have h1 : (fun t => log (softmax (fun b => θ b + t * v b) a)) =
      fun t => (θ a + t * v a) - lse fun b => θ b + t * v b := by
    funext t
    exact log_softmax _ a
  rw [h1]
  have h3 : HasDerivAt (fun t : ℝ => θ a + t * v a) (v a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (θ a)
  simp only [Eπ]
  exact h3.sub (hasDerivAt_lse θ v)

omit [Nonempty A] in
/-- **REINFORCE is unbiased**: `E_{a∼π}[r(a) (v a - E_π v)]` is the policy gradient. -/
theorem reinforce (r θ v : A → ℝ) :
    Eπ θ (fun a => r a * (v a - Eπ θ v)) = Eπ θ (fun a => r a * v a) - Eπ θ r * Eπ θ v := by
  simp only [Eπ, mul_sub, sum_sub_distrib, sum_mul]
  congr 1
  exact sum_congr rfl fun a _ => by ring

/-- **Baselines do not bias the estimator**: the score has mean zero. -/
theorem baseline (r θ v : A → ℝ) (b : ℝ) :
    Eπ θ (fun a => (r a - b) * (v a - Eπ θ v)) = Eπ θ (fun a => r a * (v a - Eπ θ v)) := by
  have h0 : Eπ θ (fun a => v a - Eπ θ v) = 0 := by
    simp only [Eπ, mul_sub, sum_sub_distrib, ← sum_mul, sum_softmax, one_mul, sub_self]
  have : Eπ θ (fun a => (r a - b) * (v a - Eπ θ v)) =
      Eπ θ (fun a => r a * (v a - Eπ θ v)) - b * Eπ θ (fun a => v a - Eπ θ v) := by
    simp only [Eπ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this, h0, mul_zero, sub_zero]

end PolicyGradient
