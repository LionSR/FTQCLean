/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TotientAverage

/-!
# The average of `φ(n)/n`

`∑_{m ≤ N} φ(m)/m = 6N/π² + O(log N)`; explicitly the error is at most `2 + log N`.

From `φ(m)/m = ∑_{d ∣ m} μ(d)/d`, the sum is `∑_{d ≤ N} (μ(d)/d) ⌊N/d⌋`. Replacing
`⌊N/d⌋` by `N/d` costs at most the harmonic sum `≤ 1 + log N`, and the main term
`N ∑_{d ≤ N} μ(d)/d²` is within `1` of `6N/π²` (`TotientAverage.abs_sub_partial_le`).

## Main results

* `TotientRatio.totient_div_eq`: `φ(m)/m = ∑_{d ∣ m} μ(d)/d`.
* `TotientRatio.abs_sum_totient_div_sub_le`: `|∑_{m ≤ N} φ(m)/m - 6N/π²| ≤ 2 + log N`.
-/

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TotientRatio

open TotientAverage

/-- `φ(m)/m = ∑_{d ∣ m} μ(d)/d`. -/
lemma totient_div_eq (m : ℕ) (hm : 0 < m) :
    (φ m : ℝ) / m = ∑ d ∈ m.divisors, (μ d : ℝ) * (1 / d) := by
  rw [totient_eq_sum m hm, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hd0' : (d : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div hdm hd0']
  field_simp

/-- **Average of `φ(n)/n`**: `|∑_{m ≤ N} φ(m)/m - 6N/π²| ≤ 2 + log N` for `N ≥ 1`. -/
theorem abs_sum_totient_div_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ m ∈ Ioc 0 N, (φ m : ℝ) / m - 6 * N / Real.pi ^ 2| ≤ 2 + Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ m ∈ Ioc 0 N, (φ m : ℝ) / m =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (1 / d) * ((N / d : ℕ) : ℝ) := by
    rw [sum_congr rfl fun m hm => totient_div_eq m (mem_Ioc.mp hm).1,
      sum_divisors_double (fun d _ => (μ d : ℝ) * (1 / d)) N]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_comm]
  set S := ∑ d ∈ range (N + 1), f d
  have hS : S = ∑ d ∈ Ioc 0 N, f d := by
    simp only [S]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have e : Ico (0 + 1) (N + 1) = Ioc 0 N := by ext k; simp only [mem_Ico, mem_Ioc]; omega
    rw [e]
    simp [f]
  have hmain : ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (1 / d) * ((N : ℝ) / d) = N * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : (d : ℝ) ≠ 0 := by
      have := (mem_Ioc.mp hd).1; positivity
    simp only [f]
    field_simp
  have herr : |∑ m ∈ Ioc 0 N, (φ m : ℝ) / m - N * S| ≤ 1 + Real.log N := by
    rw [h1, ← hmain, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * (1 / d) * ((N / d : ℕ) : ℝ) -
          (μ d : ℝ) * (1 / d) * ((N : ℝ) / d)|
        ≤ ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_Ioc] at hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
          have hq1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
          have hq2 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
            have hb : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by
              exact_mod_cast Nat.lt_div_mul_add hd.1
            rw [div_sub_one hd0.ne', div_lt_iff₀ hd0]; linarith
          rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
          have hq : |((N / d : ℕ) : ℝ) - N / d| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |(μ d : ℝ)| * (1 / d) * |((N / d : ℕ) : ℝ) - N / d|
              ≤ 1 * (1 / d) * 1 := by
                gcongr
                exact ElementaryEstimates.abs_moebius_le d
            _ = 1 / (d : ℝ) := by ring
      _ ≤ 1 + Real.log N := by
          have := harmonic_le_one_add_log N
          rwa [ElementaryEstimates.harmonic_eq] at this
  have htail := abs_sub_partial_le N hN
  have hconst : |(N : ℝ) * S - 6 * N / Real.pi ^ 2| ≤ 1 := by
    have e : (N : ℝ) * S - 6 * N / Real.pi ^ 2 = N * (S - 6 / Real.pi ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |S - 6 / Real.pi ^ 2| ≤ N * (1 / N) := by gcongr
      _ = 1 := by field_simp
  calc |∑ m ∈ Ioc 0 N, (φ m : ℝ) / m - 6 * N / Real.pi ^ 2|
      = |(∑ m ∈ Ioc 0 N, (φ m : ℝ) / m - N * S) + (N * S - 6 * N / Real.pi ^ 2)| := by ring_nf
    _ ≤ |∑ m ∈ Ioc 0 N, (φ m : ℝ) / m - N * S| + |(N : ℝ) * S - 6 * N / Real.pi ^ 2| :=
        abs_add_le _ _
    _ ≤ 2 + Real.log N := by linarith

end TotientRatio
