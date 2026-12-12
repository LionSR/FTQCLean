/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.HardyRamanujan
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Mertens' estimate for the von Mangoldt function, and the average of `ω`

* `sum_vonMangoldt_mul_div`: `∑_{n ≤ N} Λ(n) ⌊N/n⌋ = log N!`.
* `abs_sum_vonMangoldt_div_sub_log_le`: `|∑_{n ≤ N} Λ(n)/n - log N| ≤ 6`.
* `abs_sum_ω_sub_le`: `|∑_{n ≤ N} ω(n) - N log log N| ≤ 12 N` for `N ≥ 2`.
-/

open Finset Real Nat ArithmeticFunction
open scoped Chebyshev

namespace VonMangoldtMertens

/-- `∑_{n ≤ N} Λ(n) ⌊N/n⌋ = log N!`. -/
theorem sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ) * Λ n = Real.log (N ! : ℕ) := by
  have h := ElementaryEstimates.sum_mul_div (fun d => Λ d) N
  simp only [nsmul_eq_mul] at h
  rw [h, ← Real.sum_log_eq_log_factorial]
  exact sum_congr rfl fun m _ => vonMangoldt_sum

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

lemma psi_le_six (N : ℕ) (hN : 1 ≤ N) : ψ (N : ℝ) ≤ 6 * N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h := Chebyshev.psi_le hN1
  have hl := log_le_two_sqrt hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have : 2 * Real.sqrt N * Real.log N ≤ 4 * N := by nlinarith
  nlinarith

/-- **Mertens' estimate**: `|∑_{n ≤ N} Λ(n)/n - log N| ≤ 6` for `N ≥ 1`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, Λ n / n - Real.log N| ≤ 6 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac := sum_vonMangoldt_mul_div N
  have hup : Real.log (N ! : ℕ) ≤ N * ∑ n ∈ Ioc 0 N, Λ n / n := by
    rw [← hfac, mul_sum]
    refine sum_le_sum fun n _ => ?_
    have : ((N / n : ℕ) : ℝ) ≤ N / n := Nat.cast_div_le
    have h0 : 0 ≤ Λ n := vonMangoldt_nonneg
    calc ((N / n : ℕ) : ℝ) * Λ n ≤ (N / n) * Λ n := mul_le_mul_of_nonneg_right this h0
      _ = N * (Λ n / n) := by ring
  have hlo : N * ∑ n ∈ Ioc 0 N, Λ n / n - ψ (N : ℝ) ≤ Real.log (N ! : ℕ) := by
    rw [← hfac, Chebyshev.psi, Nat.floor_natCast, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hb : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast Nat.lt_div_mul_add hn.1
    have hc : (N : ℝ) / n - 1 ≤ ((N / n : ℕ) : ℝ) := by
      rw [div_sub_one hn0.ne', div_le_iff₀ hn0]; linarith
    have h0 : 0 ≤ Λ n := vonMangoldt_nonneg
    calc (N : ℝ) * (Λ n / n) - Λ n = ((N : ℝ) / n - 1) * Λ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc h0
  have hψ := psi_le_six N hN
  have hf1 := Mertens.log_factorial_le N hN
  have hf2 := Mertens.le_log_factorial N
  have h1 : (N : ℝ) * (Real.log N - 1) ≤ N * ∑ n ∈ Ioc 0 N, Λ n / n := by nlinarith
  have h2 : (N : ℝ) * ∑ n ∈ Ioc 0 N, Λ n / n ≤ N * (Real.log N + 6) := by nlinarith
  have h1' := le_of_mul_le_mul_left h1 hN0
  have h2' := le_of_mul_le_mul_left h2 hN0
  rw [abs_le]
  constructor <;> linarith

/-- **Average order of `ω`**: `|∑_{n ≤ N} ω(n) - N log log N| ≤ 12 N` for `N ≥ 2`. -/
theorem abs_sum_ω_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |∑ n ∈ Ioc 0 N, (HardyRamanujan.ω n : ℝ) - N * Real.log (Real.log N)| ≤ 12 * N := by
  obtain ⟨hlo, hup⟩ := HardyRamanujan.sum_ω_bounds N
  have hs := Mertens.abs_sum_inv_sub_log_log_le N hN
  rw [abs_le] at hs
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set s := ∑ p ∈ primesLE N, 1 / (p : ℝ)
  have h1 : (N : ℝ) * s ≤ N * (Real.log (Real.log N) + 11) :=
    mul_le_mul_of_nonneg_left (by linarith) hN0
  have h2 : (N : ℝ) * (Real.log (Real.log N) - 11) ≤ N * s :=
    mul_le_mul_of_nonneg_left (by linarith) hN0
  rw [abs_le]
  constructor <;> nlinarith

end VonMangoldtMertens
