/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Convolution identities for `φ`, `τ` and `σ`

With `φ` Euler's totient, `τ = σ₀` the number of divisors and `σ = σ₁` the divisor sum, and
`∗` Dirichlet convolution:

* `totient_mul_zeta`: `φ ∗ ζ = id` (Gauss);
* `sigma_zero_eq`: `τ = ζ ∗ ζ`, and `sigma_one_eq`: `σ = id ∗ ζ`;
* `sum_totient_mul_tau`: `∑_{d ∣ n} φ(d) τ(n/d) = σ(n)`;
* `sum_totient_mul_sigma`: `∑_{d ∣ n} φ(d) σ(n/d) = n τ(n)`;
* `sum_id_mul_id`: `∑_{d ∣ n} d · (n/d) = n τ(n)`;
* `sum_tau_eq`: `∑_{d ∣ n} τ(d) = (ζ ∗ ζ ∗ ζ)(n)`, the number of ordered factorizations
  `n = abc`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

namespace TotientConvolution

/-- Euler's totient as an arithmetic function. -/
def phi : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩

theorem phi_apply (n : ℕ) : phi n = n.totient := rfl

/-- **Gauss**: `φ ∗ ζ = id`, i.e. `∑_{d ∣ n} φ(d) = n`. -/
theorem totient_mul_zeta : phi * ζ = ArithmeticFunction.id := by
  ext n
  rw [mul_zeta_apply, ArithmeticFunction.id_apply]
  exact Nat.sum_totient n

theorem sigma_zero_eq : σ 0 = ζ * ζ := by
  rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]

theorem sigma_one_eq : σ 1 = ArithmeticFunction.id * ζ := by
  rw [← zeta_mul_pow_eq_sigma, pow_one_eq_id, mul_comm]

theorem phi_mul_sigma_zero : phi * σ 0 = σ 1 := by
  rw [sigma_zero_eq, ← mul_assoc, totient_mul_zeta, sigma_one_eq]

theorem phi_mul_sigma_one : phi * σ 1 = ArithmeticFunction.id * ArithmeticFunction.id := by
  rw [sigma_one_eq, mul_comm ArithmeticFunction.id ζ, ← mul_assoc, totient_mul_zeta]

/-- `∑_{d ∣ n} φ(d) τ(n/d) = σ(n)`. -/
theorem sum_totient_mul_tau (n : ℕ) :
    ∑ d ∈ n.divisors, d.totient * #(n / d).divisors = ∑ d ∈ n.divisors, d := by
  have h := congrArg (fun f : ArithmeticFunction ℕ => f n) phi_mul_sigma_zero
  simp only [mul_apply, sigma_one_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => phi a * σ 0 b)]
  simp only [phi_apply, sigma_zero_apply]

/-- `∑_{d ∣ n} d · (n/d) = n τ(n)`. -/
theorem sum_id_mul_id (n : ℕ) : ∑ d ∈ n.divisors, d * (n / d) = n * #n.divisors := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)

/-- `∑_{d ∣ n} φ(d) σ(n/d) = n τ(n)`. -/
theorem sum_totient_mul_sigma (n : ℕ) :
    ∑ d ∈ n.divisors, d.totient * ∑ e ∈ (n / d).divisors, e = n * #n.divisors := by
  have h := congrArg (fun f : ArithmeticFunction ℕ => f n) phi_mul_sigma_one
  simp only [mul_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => phi a * σ 1 b),
    Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.id a * ArithmeticFunction.id b)]
    at h
  simp only [phi_apply, sigma_one_apply, ArithmeticFunction.id_apply] at h
  rw [h, sum_id_mul_id]

/-- `∑_{d ∣ n} τ(d)` counts ordered factorizations `n = abc`: it is `(ζ ∗ ζ ∗ ζ)(n)`. -/
theorem sum_tau_eq (n : ℕ) :
    ∑ d ∈ n.divisors, #d.divisors = (ζ * ζ * ζ : ArithmeticFunction ℕ) n := by
  rw [mul_zeta_apply, ← sigma_zero_eq]
  simp only [sigma_zero_apply]

end TotientConvolution
