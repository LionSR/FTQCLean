/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TotientMinimalOrder
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The maximal order of the sum-of-divisors function: `σ(n) ≍ n log log n`

* `SigmaMaximalOrder.sigma_mul_totient_le`: `σ(n) φ(n) ≤ n²`, since for `p^a ∥ n`,
  `σ(p^a) φ(p^a) = p^{a-1} (p^{a+1} - 1) ≤ p^{2a}`;
* `SigmaMaximalOrder.sigma_le`: `σ(n) ≤ e¹⁴ n log log n` for `n ≥ 8`, from the minimal order
  of `φ` (`TotientMinimalOrder.le_exp_mul_totient_mul_log_log`);
* `SigmaMaximalOrder.frequently_le_sigma`: for arbitrarily large `n` (factorials `y!`),
  `n log log n ≤ 2 σ(n)`, since `σ(y!)/y! ≥ ∑_{d ≤ y} 1/d ≥ log (y + 1)` and
  `log log y! ≤ 2 log y`.

Gronwall (1913) showed `limsup σ(n) / (n log log n) = e^γ`.
-/

open Finset Real

namespace SigmaMaximalOrder

open TotientMinimalOrder

/-- `σ(n) φ(n) ≤ n²`. -/
theorem sigma_mul_totient_le (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) * n.totient ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set s := n.primeFactors
  have hσ : (ArithmeticFunction.sigma 1 n : ℝ) =
      ∏ p ∈ s, ∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    push_cast; simp [s]
  have hnp : (n : ℝ) = ∏ p ∈ s, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  calc (ArithmeticFunction.sigma 1 n : ℝ) * n.totient
      = (∏ p ∈ s, ∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i) *
          ((∏ p ∈ s, (p : ℝ) ^ (n.factorization p)) * ∏ p ∈ s, (1 - 1 / (p : ℝ))) := by
        rw [totient_real, hσ, ← hnp]
    _ = ∏ p ∈ s, ((∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i) *
          (p : ℝ) ^ (n.factorization p) * (1 - 1 / (p : ℝ))) := by
        rw [← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
    _ ≤ ∏ p ∈ s, ((p : ℝ) ^ (n.factorization p) * (p : ℝ) ^ (n.factorization p)) :=
        prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    _ = (n : ℝ) ^ 2 := by rw [prod_mul_distrib, ← hnp, sq]
  · have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have : 0 ≤ 1 - 1 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact this
    positivity
  · set a := n.factorization p
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hgeom := geom_sum_mul (p : ℝ) (a + 1)
    have hp0 : (0 : ℝ) < p := by linarith
    have key : (∑ i ∈ range (a + 1), (p : ℝ) ^ i) * (1 - 1 / p) ≤ (p : ℝ) ^ a := by
      have : (∑ i ∈ range (a + 1), (p : ℝ) ^ i) * (1 - 1 / p) =
          ((p : ℝ) ^ (a + 1) - 1) / p := by
        rw [← hgeom]; field_simp
      rw [this, div_le_iff₀ hp0, pow_succ]
      linarith
    calc (∑ i ∈ range (a + 1), (p : ℝ) ^ i) * (p : ℝ) ^ a * (1 - 1 / p)
        = (∑ i ∈ range (a + 1), (p : ℝ) ^ i) * (1 - 1 / p) * (p : ℝ) ^ a := by ring
      _ ≤ (p : ℝ) ^ a * (p : ℝ) ^ a := by gcongr

/-- **Maximal order of `σ`**: `σ(n) ≤ e¹⁴ n log log n` for `n ≥ 8`. -/
theorem sigma_le (n : ℕ) (hn : 8 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ exp 14 * n * log (log n) := by
  have h1 := sigma_mul_totient_le n
  have h2 := le_exp_mul_totient_mul_log_log n hn
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← mul_le_mul_iff_left₀ hφ]
  calc (ArithmeticFunction.sigma 1 n : ℝ) * n.totient ≤ (n : ℝ) * n := by nlinarith
    _ ≤ n * (exp 14 * n.totient * log (log n)) := by gcongr
    _ = exp 14 * n * log (log n) * n.totient := by ring

lemma sigma_eq_sum (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) / d := by
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)]
  have := Nat.pos_of_mem_divisors hd
  positivity

/-- **The maximal order is attained** (factorials): for arbitrarily large `n`,
`n log log n ≤ 2 σ(n)`. -/
theorem frequently_le_sigma (N : ℕ) :
    ∃ n ≥ N, (n : ℝ) * log (log n) ≤ 2 * ArithmeticFunction.sigma 1 n := by
  set y := max N 2
  have hy2 : 2 ≤ y := le_max_right _ _
  set n := y.factorial
  refine ⟨n, (le_max_left N 2).trans (Nat.self_le_factorial y), ?_⟩
  have hy : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hn2 : (2 : ℝ) ≤ n := by
    exact_mod_cast hy2.trans (Nat.self_le_factorial y)
  have hn0 : (0 : ℝ) < n := by linarith
  -- `σ(n)/n ≥ ∑_{d ≤ y} 1/d ≥ log (y + 1)`
  have hσ : (n : ℝ) * log ((y : ℝ) + 1) ≤ ArithmeticFunction.sigma 1 n := by
    rw [sigma_eq_sum]
    have hsub : Icc 1 y ⊆ n.divisors := by
      intro d hd
      rw [mem_Icc] at hd
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_factorial (by omega) hd.2, (Nat.factorial_pos y).ne'⟩
    calc (n : ℝ) * log ((y : ℝ) + 1) ≤ n * harmonic y := by
          gcongr; exact_mod_cast log_add_one_le_harmonic y
      _ = ∑ d ∈ Icc 1 y, (n : ℝ) / d := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          exact sum_congr rfl fun d _ => by rw [div_eq_mul_inv]
      _ ≤ ∑ d ∈ n.divisors, (n : ℝ) / d :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  -- `log log n ≤ 2 log y`
  have hlogn : log (n : ℝ) ≤ (y : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ≤ (y : ℝ) ^ y := by exact_mod_cast Nat.factorial_le_pow y
    calc log (n : ℝ) ≤ log ((y : ℝ) ^ y) := log_le_log hn0 h1
      _ = y * log y := by rw [log_pow]
      _ ≤ y * y := by
          gcongr; exact (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      _ = (y : ℝ) ^ 2 := by ring
  have hloglog : log (log (n : ℝ)) ≤ 2 * log ((y : ℝ) + 1) := by
    have hpos : 0 < log (n : ℝ) := log_pos (by linarith)
    calc log (log (n : ℝ)) ≤ log ((y : ℝ) ^ 2) := log_le_log hpos hlogn
      _ = 2 * log y := by rw [log_pow]; push_cast; ring
      _ ≤ 2 * log ((y : ℝ) + 1) := by gcongr; linarith
  calc (n : ℝ) * log (log n) ≤ n * (2 * log ((y : ℝ) + 1)) := by gcongr
    _ = 2 * (n * log ((y : ℝ) + 1)) := by ring
    _ ≤ 2 * ArithmeticFunction.sigma 1 n := by gcongr

end SigmaMaximalOrder
