/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TotientAverage
import Mathlib.NumberTheory.ZetaValues

/-!
# The average order of the sum-of-divisors function

`|∑_{m ≤ N} σ(m) - π² N² / 12| ≤ N (1 + log N)` for `N ≥ 1`.

The proof writes `σ(m) = ∑_{d ∣ m} m/d`, double counts `d k ≤ N` to get
`∑_{m ≤ N} σ(m) = ∑_{d ≤ N} ⌊N/d⌋(⌊N/d⌋ + 1)/2`, and compares with
`(N²/2) ∑_{d ≤ N} 1/d²`, using `ζ(2) = π²/6` with the tail bound `∑_{d > N} 1/d² ≤ 1/N`.
-/

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace SigmaAverage

/-- The tail bound `|∑_{d ≤ N} 1/d² - π²/6| ≤ 1/N`. -/
theorem abs_sub_partial_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ range (N + 1), 1 / (d : ℝ) ^ 2 - Real.pi ^ 2 / 6| ≤ (1 : ℝ) / N := by
  have ht := hasSum_zeta_two.tendsto_sum_nat
  have ht2 := (ht.sub_const (∑ d ∈ range (N + 1), 1 / (d : ℝ) ^ 2)).abs
  rw [abs_sub_comm]
  refine le_of_tendsto ht2 (Filter.eventually_atTop.mpr ⟨N + 1, fun K hK => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [← sum_range_add_sum_Ico _ hK, add_sub_cancel_left]
  rw [abs_of_nonneg (sum_nonneg fun d _ => by positivity)]
  refine (TotientAverage.sum_inv_sq_Ico_le N j hN).trans ?_
  have : 0 ≤ 1 / ((N + j : ℕ) : ℝ) := by positivity
  linarith

lemma sigma_eq_sum (m : ℕ) : (σ 1 m : ℝ) = ∑ d ∈ m.divisors, ((m / d : ℕ) : ℝ) := by
  rw [sigma_one_apply, Nat.cast_sum]
  exact (Nat.sum_div_divisors m (fun d => (d : ℝ))).symm

/-- **Average order of `σ`**: for `N ≥ 1`, `|∑_{m ≤ N} σ(m) - π² N²/12| ≤ N (1 + log N)`. -/
theorem abs_sum_sigma_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ m ∈ Ioc 0 N, (σ 1 m : ℝ) - Real.pi ^ 2 * N ^ 2 / 12| ≤ N * (1 + Real.log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ m ∈ Ioc 0 N, (σ 1 m : ℝ) =
      ∑ d ∈ Ioc 0 N, (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    rw [sum_congr rfl fun m _ => sigma_eq_sum m,
      TotientAverage.sum_divisors_double (fun _ k => (k : ℝ)) N]
    refine sum_congr rfl fun d _ => ?_
    rw [TotientAverage.sum_Ioc_id]
  set S := ∑ d ∈ range (N + 1), 1 / (d : ℝ) ^ 2
  have hS : S = ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 := by
    simp only [S]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have e : Ico (0 + 1) (N + 1) = Ioc 0 N := by ext k; simp only [mem_Ico, mem_Ioc]; omega
    rw [e]
    simp
  have hmain : ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) ^ 2 / 2 = (N : ℝ) ^ 2 / 2 * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : (d : ℝ) ≠ 0 := by
      have := (mem_Ioc.mp hd).1; positivity
    field_simp
  have herr : |∑ m ∈ Ioc 0 N, (σ 1 m : ℝ) - (N : ℝ) ^ 2 / 2 * S| ≤
      N / 2 * (1 + Real.log N) := by
    rw [h1, ← hmain, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / d) ^ 2 / 2|
        ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) / 2 * (1 / d) := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_Ioc] at hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
          have hx : (1 : ℝ) ≤ (N : ℝ) / d := by
            rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hd.2
          have hq1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
          have hq2 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
            have hb : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by
              exact_mod_cast Nat.lt_div_mul_add hd.1
            rw [div_sub_one hd0.ne', div_lt_iff₀ hd0]; linarith
          refine (TotientAverage.gauss_err (Nat.cast_nonneg _) hq2 hq1 hx).trans (le_of_eq ?_)
          ring
      _ = (N : ℝ) / 2 * ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) := by rw [mul_sum]
      _ ≤ (N : ℝ) / 2 * (1 + Real.log N) := by
          gcongr
          have := harmonic_le_one_add_log N
          rwa [ElementaryEstimates.harmonic_eq] at this
  have htail := abs_sub_partial_le N hN
  have hconst : |(N : ℝ) ^ 2 / 2 * S - Real.pi ^ 2 * N ^ 2 / 12| ≤ (N : ℝ) / 2 := by
    have e : (N : ℝ) ^ 2 / 2 * S - Real.pi ^ 2 * N ^ 2 / 12 =
        (N : ℝ) ^ 2 / 2 * (S - Real.pi ^ 2 / 6) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ) ^ 2 / 2 * |S - Real.pi ^ 2 / 6| ≤ (N : ℝ) ^ 2 / 2 * (1 / N) := by gcongr
      _ = (N : ℝ) / 2 := by field_simp
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc |∑ m ∈ Ioc 0 N, (σ 1 m : ℝ) - Real.pi ^ 2 * N ^ 2 / 12|
      ≤ |∑ m ∈ Ioc 0 N, (σ 1 m : ℝ) - (N : ℝ) ^ 2 / 2 * S| +
          |(N : ℝ) ^ 2 / 2 * S - Real.pi ^ 2 * N ^ 2 / 12| := abs_sub_le _ _ _
    _ ≤ N / 2 * (1 + Real.log N) + N / 2 := add_le_add herr hconst
    _ ≤ N * (1 + Real.log N) := by nlinarith

end SigmaAverage
