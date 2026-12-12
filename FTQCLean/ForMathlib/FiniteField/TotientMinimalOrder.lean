/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The minimal order of Euler's function: `φ(n) ≍ n / log log n`

* `TotientMinimalOrder.le_exp_mul_totient_mul_log_log`: `n ≤ e¹⁴ φ(n) log log n` for `n ≥ 8`;
* `TotientMinimalOrder.frequently_totient_mul_log_log_le`: for arbitrarily large `n`
  (primorials), `φ(n) log log n ≤ 2 e¹² n`.

So `liminf φ(n) log log n / n` is positive and finite (Landau showed it equals `e^{-γ}`).

## Proof

`φ(n)/n = ∏_{p ∣ n} (1 - 1/p)`. Split at `N = ⌊log n⌋`:

* primes `p ≤ N`: the product is at least `∏_{p ≤ N} (1 - 1/p) ≥ e^{-12} / log N`
  (Mertens' third theorem, `ElementaryEstimates.exp_bounds_log_mul_prod`);
* primes `p > N`: since `(N + 1)^k ≤ n < e^{N + 1}`, there are `k < N + 1` of them, and
  `1 - 1/p ≥ e^{-2/p} ≥ e^{-2/(N+1)}`, so they contribute at least `e^{-2}`.

For the converse take `n = y#`: `φ(n)/n = ∏_{p ≤ y} (1 - 1/p) ≤ e¹² / log y` and
`log n = θ(y) ≤ y²`, and Bertrand's postulate makes `n` large.
-/

open Finset Real

namespace TotientMinimalOrder

lemma totient_real (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [one_div] using this

lemma exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp (-2 * x) ≤ 1 - x := by
  have h := add_one_le_exp (2 * x)
  rw [show -2 * x = -(2 * x) by ring, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  nlinarith

/-- **Minimal order of Euler's function**: `n ≤ e¹⁴ φ(n) log log n` for `n ≥ 8`. -/
theorem le_exp_mul_totient_mul_log_log (n : ℕ) (hn : 8 ≤ n) :
    (n : ℝ) ≤ exp 14 * n.totient * log (log n) := by
  classical
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 2 ≤ log (n : ℝ) := by
    rw [le_log_iff_exp_le hn0]
    have h := exp_one_lt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [this]; nlinarith [exp_pos 1]
  set N := ⌊log (n : ℝ)⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hlogn)
  have hNle : (N : ℝ) ≤ log n := Nat.floor_le (by linarith)
  have hNlt : log (n : ℝ) < N + 1 := Nat.lt_floor_add_one _
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  set s := n.primeFactors
  set S := s.filter (· ≤ N)
  set B := s.filter (fun p => ¬ p ≤ N)
  have hpos : ∀ p ∈ s, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact ⟨by rw [sub_nonneg, div_le_one (by linarith)]; exact this,
      by have : 0 ≤ 1 / (p : ℝ) := by positivity
         linarith⟩
  -- small primes: Mertens' third theorem
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  have hS : exp (-12) / log N ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    have hm := (ElementaryEstimates.exp_bounds_log_mul_prod N hN2).1
    have hsub : S ⊆ Nat.primesLE N := by
      intro p hp
      simp only [S, mem_filter] at hp
      rw [Nat.primesLE, Nat.mem_primesBelow]
      exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
    have hle : ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      rw [← prod_sdiff hsub]
      have hf : ∀ p ∈ Nat.primesLE N, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
        intro p hp
        rw [Nat.primesLE, Nat.mem_primesBelow] at hp
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
        exact ⟨by rw [sub_nonneg, div_le_one (by linarith)]; exact this,
          by have : 0 ≤ 1 / (p : ℝ) := by positivity
             linarith⟩
      have h1 : ∏ p ∈ Nat.primesLE N \ S, (1 - 1 / (p : ℝ)) ≤ 1 :=
        prod_le_one₀ (fun p hp => (hf p (mem_sdiff.mp hp).1).1)
          fun p hp => (hf p (mem_sdiff.mp hp).1).2
      have h2 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
        prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).1
      nlinarith
    rw [div_le_iff₀ hlogN]
    have := mul_le_mul_of_nonneg_left hle hlogN.le
    linarith
  -- large primes: there are fewer than `N + 1` of them
  have hBcard : (#B : ℝ) < N + 1 := by
    have h1 : (N + 1) ^ #B ≤ n := by
      calc (N + 1) ^ #B ≤ ∏ p ∈ B, p := pow_card_le_prod _ _ _ fun p hp => by
            simp only [B, mem_filter] at hp; omega
        _ ≤ ∏ p ∈ s, p := prod_le_prod_of_subset_of_one_le (filter_subset _ _)
            fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
        _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    have h2 : exp (#B : ℝ) ≤ n := by
      calc exp (#B : ℝ) = exp 1 ^ #B := by rw [exp_one_pow]
        _ ≤ ((N : ℝ) + 1) ^ #B := by
            gcongr
            have := exp_one_lt_d9; linarith
        _ ≤ n := by exact_mod_cast h1
    have h3 : (n : ℝ) < exp (N + 1) := by
      rw [← exp_log hn0]; exact exp_lt_exp.mpr hNlt
    exact exp_lt_exp.mp (h2.trans_lt h3)
  have hB : exp (-2) ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := by
    calc exp (-2) ≤ exp (-2 * (#B : ℝ) / (N + 1)) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; nlinarith
      _ = ∏ p ∈ B, exp (-2 * (1 / ((N : ℝ) + 1))) := by
          rw [← exp_sum, sum_const, nsmul_eq_mul]; congr 1; ring
      _ ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := by
          refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p hp => ?_
          simp only [B, mem_filter, not_le] at hp
          have hp1 : (N : ℝ) + 1 ≤ p := by exact_mod_cast hp.2
          calc exp (-2 * (1 / ((N : ℝ) + 1))) ≤ exp (-2 * (1 / (p : ℝ))) := by
                refine exp_le_exp.mpr ?_
                have : 1 / (p : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity) hp1
                linarith
            _ ≤ 1 - 1 / (p : ℝ) := exp_neg_two_mul_le (by positivity) (by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hsplit : ∏ p ∈ s, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, (1 - 1 / (p : ℝ)) :=
    (prod_filter_mul_prod_filter_not s (· ≤ N) _).symm
  have hloglog : log (N : ℝ) ≤ log (log n) := log_le_log (by linarith) hNle
  rw [totient_real, hsplit]
  have hQ : exp (-12) / log N * exp (-2) ≤
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, (1 - 1 / (p : ℝ)) :=
    mul_le_mul hS hB (by positivity) (prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).1)
  have he : exp 14 * (exp (-12) / log N * exp (-2)) = 1 / log N := by
    have : exp 14 * exp (-12) * exp (-2) = 1 := by
      rw [← exp_add, ← exp_add]; norm_num
    field_simp
    linarith
  calc (n : ℝ) ≤ n * (log (log n) / log N) := by
        rw [le_mul_iff_one_le_right hn0, one_le_div hlogN]; exact hloglog
    _ = exp 14 * (n * (exp (-12) / log N * exp (-2))) * log (log n) := by
        rw [mul_left_comm, he]; ring
    _ ≤ exp 14 * (n * ((∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, (1 - 1 / (p : ℝ)))) *
          log (log n) := by
        have : 0 ≤ log (log (n : ℝ)) := log_nonneg (by linarith)
        gcongr


/-- **The minimal order is attained** (primorials): for arbitrarily large `n`,
`e^{-12} φ(n) log log n ≤ 2 n`. -/
theorem frequently_totient_mul_log_log_le (N : ℕ) :
    ∃ n ≥ N, exp (-12) * n.totient * log (log n) ≤ 2 * n := by
  obtain ⟨q, hq, hNq, hqy⟩ := Nat.exists_prime_lt_and_le_two_mul (N + 1) (by omega)
  set y := 2 * (N + 1)
  set n := primorial y
  have hy2 : 2 ≤ y := by omega
  have hqmem : q ∈ Nat.primesLE y := by
    rw [Nat.primesLE, Nat.mem_primesBelow]; exact ⟨by omega, hq⟩
  have hqn : q ≤ n := Nat.le_of_dvd (primorial_pos y) (by
    simp only [n, primorial]
    exact dvd_prod_of_mem _ (by simpa [Nat.primesLE, Nat.primesBelow] using hqmem))
  refine ⟨n, by omega, ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hq.two_le.trans hqn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hlogy : 0 < log (y : ℝ) := log_pos (by linarith)
  have hP := (ElementaryEstimates.exp_bounds_log_mul_prod y hy2).2
  have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ)) := by
    refine prod_nonneg fun p hp => ?_
    rw [Nat.primesLE, Nat.mem_primesBelow] at hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hlogn : log (n : ℝ) ≤ (y : ℝ) ^ 2 := by
    have h1 : Chebyshev.theta y = log n := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    have h2 := Chebyshev.theta_le_log4_mul_x (x := y) (by positivity)
    have h4 : log (4 : ℝ) < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    rw [← h1]; nlinarith
  have hloglog : log (log (n : ℝ)) ≤ 2 * log y := by
    have hpos : 0 < log (n : ℝ) := log_pos (by linarith)
    calc log (log (n : ℝ)) ≤ log ((y : ℝ) ^ 2) := log_le_log hpos hlogn
      _ = 2 * log y := by rw [log_pow]; push_cast; ring
  rw [totient_real, primeFactors_primorial]
  calc exp (-12) * (n * ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ))) * log (log n)
      ≤ exp (-12) * (n * ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ))) * (2 * log y) := by
        gcongr
    _ = 2 * n * exp (-12) * (log y * ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ))) := by ring
    _ ≤ 2 * n * exp (-12) * exp 12 := by gcongr
    _ = 2 * n := by rw [mul_assoc, ← exp_add]; norm_num

end TotientMinimalOrder
