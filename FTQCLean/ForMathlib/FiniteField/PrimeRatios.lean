/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.NthPrimeAsymptotic
import FTQCLean.ForMathlib.FiniteField.PrimesShortInterval

/-!
# Consecutive primes and ratios of primes

Two consequences of the prime number theorem.

## Main results

* `ElementaryPNT.tendsto_nth_prime_succ_div`: `p_{n+1} / p_n → 1`.
* `ElementaryPNT.exists_prime_div_mem_Ioo`: the ratios `p / q` of primes are dense in `(0, ∞)`.
-/

open Finset Real Filter Topology
open Nat (nth)

namespace ElementaryPNT

/-- The ratio of consecutive primes tends to `1`. -/
theorem tendsto_nth_prime_succ_div :
    Tendsto (fun n : ℕ => (nth Nat.Prime (n + 1) : ℝ) / nth Nat.Prime n) atTop (𝓝 1) := by
  have h0 := tendsto_nth_prime_div
  have h1 := h0.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `(n+1) log (n+1) / (n log n) → 1`
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_zero.comp hn).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    simp only [Function.comp]
    field_simp
  have h := ((h1.mul h2).mul tendsto_log_succ_div_log).div h0 one_ne_zero
  rw [mul_one, mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn1
  have hn0 : (1 : ℝ) < n := by exact_mod_cast hn1
  have hl : 0 < Real.log n := Real.log_pos hn0
  have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hp : (2 : ℝ) ≤ nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  simp only [Function.comp, Pi.div_apply, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Ratios of primes are dense**: for `0 < a < b` there are primes `p, q` with
`a < p / q < b`. -/
theorem exists_prime_div_mem_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a < (p : ℝ) / q ∧ (p : ℝ) / q < b := by
  set ε := (b - a) / (2 * a) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεb : (1 + ε) * a < b := by
    have : (1 + ε) * a = a + (b - a) / 2 := by rw [hε]; field_simp
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 (eventually_exists_prime hε0)
  obtain ⟨q, hqX, hq⟩ := Nat.exists_infinite_primes ⌈X / a⌉₊
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hXq : X ≤ a * q := by
    have : X / a ≤ q := (Nat.ceil_le.1 hqX)
    rw [div_le_iff₀ ha] at this
    linarith
  obtain ⟨p, hp, hp1, hp2⟩ := hX (a * q) hXq
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · rw [lt_div_iff₀ hq0]; exact hp1
  · rw [div_lt_iff₀ hq0]
    have : (1 + ε) * (a * q) < b * q := by nlinarith
    linarith

end ElementaryPNT
