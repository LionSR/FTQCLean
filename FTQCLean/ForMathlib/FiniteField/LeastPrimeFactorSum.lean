/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SumOfPrimes

/-!
# The sum of least prime factors

`∑_{2 ≤ n ≤ N} lpf(n) ~ N² / (2 log N)`: the primes contribute `∑_{p ≤ N} p ~ N²/(2 log N)`
(`SumOfPrimes.tendsto_sum_primes`), while a composite `n ≤ N` has `lpf(n) ≤ √N`, so the
composites contribute at most `N^{3/2} = o(N² / log N)`.
-/

open Finset Real Filter Topology

namespace LeastPrimeFactor

lemma filter_prime_eq (N : ℕ) : {n ∈ Icc 2 N | n.Prime} = Nat.primesLE N := by
  ext n
  simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.two_le, h⟩, hp⟩

lemma sum_split (N : ℕ) :
    ∑ n ∈ Icc 2 N, (n.minFac : ℝ) =
      ∑ p ∈ Nat.primesLE N, (p : ℝ) + ∑ n ∈ Icc 2 N with ¬n.Prime, (n.minFac : ℝ) := by
  rw [← sum_filter_add_sum_filter_not (Icc 2 N) Nat.Prime, filter_prime_eq]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [(Nat.mem_primesLE.1 hp).2.minFac_eq]

lemma composite_le (N : ℕ) :
    ∑ n ∈ Icc 2 N with ¬n.Prime, (n.minFac : ℝ) ≤ N * Real.sqrt N := by
  calc ∑ n ∈ Icc 2 N with ¬n.Prime, (n.minFac : ℝ)
      ≤ ∑ _n ∈ Icc 2 N with ¬_n.Prime, Real.sqrt N := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_filter, mem_Icc] at hn
        have h := Nat.minFac_sq_le_self (by omega) hn.2
        have h' : ((n.minFac : ℝ)) ^ 2 ≤ N := by exact_mod_cast h.trans hn.1.2
        exact Real.le_sqrt_of_sq_le h'
    _ = #{n ∈ Icc 2 N | ¬n.Prime} * Real.sqrt N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * Real.sqrt N := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have : #{n ∈ Icc 2 N | ¬n.Prime} ≤ N :=
          (card_filter_le _ _).trans (by simp)
        exact_mod_cast this

/-- **The sum of least prime factors**: `∑_{2 ≤ n ≤ N} lpf(n) ~ N² / (2 log N)`. -/
theorem tendsto_sum_minFac :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 2 N, (n.minFac : ℝ)) * Real.log N / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2)) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun N : ℕ => (∑ n ∈ Icc 2 N with ¬n.Prime, (n.minFac : ℝ)) *
      Real.log N / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hl := (ElementaryPNT.tendsto_log_div_rpow (r := 1 / 2) (by norm_num)).comp hn
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
      have hs : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
      simp only [Function.comp_apply]
      rw [← hs, div_le_div_iff₀ (by positivity) hs0]
      have h := mul_le_mul_of_nonneg_right (composite_le N) hl0
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
      calc (∑ n ∈ Icc 2 N with ¬n.Prime, (n.minFac : ℝ)) * Real.log N * Real.sqrt N
          ≤ N * Real.sqrt N * Real.log N * Real.sqrt N :=
            mul_le_mul_of_nonneg_right h hs0.le
        _ = Real.log N * (N : ℝ) ^ 2 := by
            linear_combination ((N : ℝ) * Real.log N) * hsq
  have h := SumOfPrimes.tendsto_sum_primes.add hE
  rw [add_zero] at h
  refine h.congr fun N => ?_
  rw [sum_split, add_mul, add_div]

end LeastPrimeFactor
