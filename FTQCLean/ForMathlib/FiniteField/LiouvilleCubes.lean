/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Liouville's divisor-cube identity

* `nicomachus`: `∑_{j < m} (j + 1)³ = (∑_{j < m} (j + 1))²`;
* `liouville`: for every `n`, with `τ` the number-of-divisors function,
  `∑_{d ∣ n} τ(d)³ = (∑_{d ∣ n} τ(d))²`.

Both sides are multiplicative, and on `n = p^i` the identity is Nicomachus's theorem, since
`τ(p^j) = j + 1`. Liouville observed that this gives infinitely many multisets of integers
whose sum of cubes is the square of their sum.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

namespace LiouvilleCubes

theorem two_mul_sum_range (m : ℕ) : 2 * ∑ j ∈ range m, (j + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

/-- **Nicomachus's theorem**: `1³ + ⋯ + m³ = (1 + ⋯ + m)²`. -/
theorem nicomachus (m : ℕ) : ∑ j ∈ range m, (j + 1) ^ 3 = (∑ j ∈ range m, (j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have h := two_mul_sum_range m
    set s := ∑ j ∈ range m, (j + 1)
    have : 4 * ((s + (m + 1)) ^ 2) = 4 * (s ^ 2 + (m + 1) ^ 3) := by
      have : 4 * ((s + (m + 1)) ^ 2) = 4 * s ^ 2 + 4 * (2 * s) * (m + 1) + 4 * (m + 1) ^ 2 := by
        ring
      rw [this, h]; ring
    omega

/-- `n ↦ ∑_{d ∣ n} τ(d)³`. -/
noncomputable def lhs : ArithmeticFunction ℕ := (σ 0).ppow 3 * ζ

/-- `n ↦ (∑_{d ∣ n} τ(d))²`. -/
noncomputable def rhs : ArithmeticFunction ℕ := (σ 0 * ζ).ppow 2

theorem lhs_apply (n : ℕ) : lhs n = ∑ d ∈ n.divisors, (#d.divisors) ^ 3 := by
  rw [lhs, mul_zeta_apply]
  exact sum_congr rfl fun d _ => by rw [ppow_apply (by norm_num), sigma_zero_apply]

theorem rhs_apply (n : ℕ) : rhs n = (∑ d ∈ n.divisors, #d.divisors) ^ 2 := by
  rw [rhs, ppow_apply (by norm_num), mul_zeta_apply]
  simp only [sigma_zero_apply]

/-- **Liouville's identity**: `∑_{d ∣ n} τ(d)³ = (∑_{d ∣ n} τ(d))²`. -/
theorem liouville (n : ℕ) :
    ∑ d ∈ n.divisors, (#d.divisors) ^ 3 = (∑ d ∈ n.divisors, #d.divisors) ^ 2 := by
  rw [← lhs_apply, ← rhs_apply]
  have hl : lhs.IsMultiplicative := (isMultiplicative_sigma.ppow).mul isMultiplicative_zeta
  have hr : rhs.IsMultiplicative := (isMultiplicative_sigma.mul isMultiplicative_zeta).ppow
  have := (IsMultiplicative.eq_iff_eq_on_prime_powers lhs hl rhs hr).mpr fun p i hp => by
    rw [lhs_apply, rhs_apply, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
    simp only [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    exact nicomachus (i + 1)
  rw [this]

end LiouvilleCubes
