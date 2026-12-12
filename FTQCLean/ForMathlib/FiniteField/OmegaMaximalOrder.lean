/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WigertDivisor

/-!
# The maximal order of `ω(n)`

`limsup ω(n) log log n / log n = 1` (Ramanujan, 1915), where `ω(n) = #n.primeFactors`:

* `OmegaMaximalOrder.eventually_card_primeFactors_le`: for every `δ > 0`, eventually
  `ω(n) ≤ (1 + δ) log n / log log n`;
* `OmegaMaximalOrder.frequently_le_card_primeFactors`: for arbitrarily large `n` (primorials),
  `log n ≤ (log log n + log 2) ω(n)`.

The upper bound follows from Wigert's theorem (`Wigert.eventually_log_card_divisors_le`) and
`d(n) ≥ 2^{ω(n)}`. For the lower bound, `n = y#` has `ω(n) = π(y)` and `log n = θ(y) ≤ π(y) log y`,
with `θ(y) ≥ y/2` (`Wigert.theta_ge_half`).
-/

open Finset Real Filter

namespace OmegaMaximalOrder

/-- `d(n) ≥ 2^{ω(n)}`. -/
lemma two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ #n.primeFactors ≤ #n.divisors := by
  rw [DivisorBound.card_divisors_eq_prod hn, ← prod_const]
  refine prod_le_prod fun p hp => ?_
  have : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- **Maximal order of `ω`** (Ramanujan, 1915): for every `δ > 0`, eventually
`ω(n) ≤ (1 + δ) log n / log log n`. -/
theorem eventually_card_primeFactors_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (#n.primeFactors : ℝ) ≤ (1 + δ) * log n / log (log n) := by
  filter_upwards [Wigert.eventually_log_card_divisors_le hδ, eventually_ge_atTop 1]
    with n h hn
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have h1 : (#n.primeFactors : ℝ) * log 2 ≤ log (#n.divisors : ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity)
      (by exact_mod_cast two_pow_card_primeFactors_le (by omega : n ≠ 0))
  have h2 := h1.trans h
  rw [show (1 + δ) * log 2 * log n / log (log n) = ((1 + δ) * log n / log (log n)) * log 2 by
    ring] at h2
  exact le_of_mul_le_mul_right h2 hl2

/-- **The maximal order is attained** (primorials): for arbitrarily large `n`,
`log n ≤ (log log n + log 2) ω(n)`. -/
theorem frequently_le_card_primeFactors (N : ℕ) :
    ∃ n ≥ N, log n ≤ (log (log n) + log 2) * #n.primeFactors := by
  set y := max (10 ^ 8) (2 * N)
  have hy : 10 ^ 8 ≤ y := le_max_left _ _
  have hyN : 2 * N ≤ y := le_max_right _ _
  set n := primorial y
  have hθ : Chebyshev.theta y = log n := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hθge := Wigert.theta_ge_half y hy
  have hy' : (10 : ℝ) ^ 8 ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogn : (y : ℝ) / 2 ≤ log n := hθ ▸ hθge
  have hω : n.primeFactors = Nat.primesLE y := primeFactors_primorial y
  have hθle : log (n : ℝ) ≤ #(Nat.primesLE y) * log y := by
    rw [← hθ, Chebyshev.theta_eq_sum_primesLE_log]
    calc ∑ p ∈ Nat.primesLE y, log (p : ℝ) ≤ ∑ p ∈ Nat.primesLE y, log (y : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hp' := hp
          rw [Nat.primesLE, Nat.mem_primesBelow] at hp'
          exact log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast (by omega : p ≤ y))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · have : (N : ℝ) ≤ n := by
      have h1 : (N : ℝ) ≤ y / 2 := by
        have : ((2 * N : ℕ) : ℝ) ≤ y := by exact_mod_cast hyN
        push_cast at this; linarith
      have h2 : log (n : ℝ) ≤ n := (log_le_sub_one_of_pos (by
        exact_mod_cast (primorial_pos y))).trans (by linarith)
      linarith
    exact_mod_cast this
  · rw [hω]
    have hlogy : log (y : ℝ) ≤ log (log n) + log 2 := by
      rw [← log_mul (by linarith) (by norm_num)]
      exact log_le_log hy0 (by linarith)
    have hπ : (0 : ℝ) ≤ #(Nat.primesLE y) := by positivity
    calc log (n : ℝ) ≤ #(Nat.primesLE y) * log y := hθle
      _ ≤ #(Nat.primesLE y) * (log (log n) + log 2) := by gcongr
      _ = _ := by ring

end OmegaMaximalOrder
