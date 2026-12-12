/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TwinPrimeSieve
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Brun's theorem: the reciprocals of the twin primes have a finite sum

`∑_{p, p + 2 prime} 1/p < ∞` (Brun, 1919), with the explicit bound `∑ 1/p ≤ 115272`.

## Proof

Split the series into dyadic blocks `[2^k, 2^{k+1})`. Each block is at most
`π₂(2^{k+1}) / 2^k`, and the Selberg-sieve bound
`π₂(N) ≤ 7200 N / (log N)² + 9 √N` (`TwinPrimeSieve.card_twin_primes_le_log_sq`) gives
`π₂(2^{k+1}) / 2^k ≤ 57600 / (k + 1)² + 18 (3/4)^k`, using `log 2 ≥ 1/2`. Both sums over `k`
converge: `∑ 1/(k+1)² ≤ 2` and `∑ (3/4)^k ≤ 4`.

## Main results

* `BrunSum.sum_block_le`, `BrunSum.twinCount_div_le`: the dyadic estimates.
* `BrunSum.sum_range_le`: the partial sums are `≤ 115272`.
* `BrunSum.summable_twin_reciprocals`: **Brun's theorem**.
* `BrunSum.tsum_le`: Brun's constant is `≤ 115272`.
-/

open Finset

namespace BrunSum

/-- The `p`-th term of Brun's series: `1/p` if `p` and `p + 2` are both prime, else `0`. -/
noncomputable def a (p : ℕ) : ℝ := if p.Prime ∧ (p + 2).Prime then 1 / p else 0

lemma a_nonneg (p : ℕ) : 0 ≤ a p := by
  unfold a; split_ifs <;> positivity

/-- The twin-prime counting function. -/
def twinCount (N : ℕ) : ℕ := #{p ∈ range N | p.Prime ∧ (p + 2).Prime}

/-- A dyadic block of Brun's series is at most `π₂(2^{k+1}) / 2^k`. -/
lemma sum_block_le (k : ℕ) :
    ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), a p ≤ (twinCount (2 ^ (k + 1)) : ℝ) / 2 ^ k := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), a p
      ≤ ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)),
          (if p.Prime ∧ (p + 2).Prime then (1 : ℝ) else 0) / 2 ^ k := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_Ico] at hp
        unfold a
        split_ifs
        · rw [div_le_div_iff_of_pos_left one_pos (by exact_mod_cast
            (Nat.pos_of_ne_zero (by positivity)).trans_le hp.1) h2k]
          exact_mod_cast hp.1
        · simp
    _ = (#{p ∈ Ico (2 ^ k) (2 ^ (k + 1)) | p.Prime ∧ (p + 2).Prime} : ℝ) / 2 ^ k := by
        rw [← sum_div, sum_boole]
    _ ≤ (twinCount (2 ^ (k + 1)) : ℝ) / 2 ^ k := by
        refine div_le_div_of_nonneg_right ?_ h2k.le
        refine Nat.cast_le.mpr (card_le_card fun p hp => ?_)
        simp only [mem_filter, mem_Ico, mem_range] at hp ⊢
        exact ⟨hp.1.2, hp.2⟩

/-- `π₂(2^{k+1}) / 2^k ≤ 57600 / (k + 1)² + 18 (3/4)^k`. -/
lemma twinCount_div_le (k : ℕ) :
    (twinCount (2 ^ (k + 1)) : ℝ) / 2 ^ k ≤ 57600 / ((k : ℝ) + 1) ^ 2 + 18 * (3 / 4) ^ k := by
  have hN : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := TwinPrimeSieve.card_twin_primes_le_log_sq _ hN
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast at h
  have hlog : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogge : ((k : ℝ) + 1) ^ 2 / 4 ≤ Real.log ((2 : ℝ) ^ (k + 1)) ^ 2 := by
    rw [hlog, mul_pow]
    have : (1 : ℝ) / 4 ≤ Real.log 2 ^ 2 := by nlinarith
    nlinarith
  have hmain : 7200 * (2 : ℝ) ^ (k + 1) / Real.log ((2 : ℝ) ^ (k + 1)) ^ 2 ≤
      57600 / ((k : ℝ) + 1) ^ 2 * 2 ^ k := by
    have hq : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 / 4 := by positivity
    calc 7200 * (2 : ℝ) ^ (k + 1) / Real.log ((2 : ℝ) ^ (k + 1)) ^ 2
        ≤ 7200 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) hq hlogge
      _ = 57600 / ((k : ℝ) + 1) ^ 2 * 2 ^ k := by
          rw [pow_succ]; field_simp; ring
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (k + 1)) ≤ 2 * (3 / 2) ^ k := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, pow_succ]
    have : (2 : ℝ) ^ k ≤ ((3 / 2) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    nlinarith
  have hgeo : 2 * ((3 : ℝ) / 2) ^ k = 2 * (3 / 4) ^ k * 2 ^ k := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [div_le_iff₀ h2k]
  rw [hgeo] at hsqrt
  unfold twinCount
  linarith

lemma sum_inv_succ_sq_le (K : ℕ) : ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have e : ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 = ∑ b ∈ Icc 1 K, (1 : ℝ) / (b : ℝ) ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun k _ => ?_
    push_cast; ring
  rw [e]; exact BrunTitchmarsh.sum_inv_sq_le K

lemma sum_geom_le (K : ℕ) : ∑ k ∈ range K, ((3 : ℝ) / 4) ^ k ≤ 4 := by
  rw [range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
  norm_num

lemma sum_range_two_pow_eq (K : ℕ) :
    ∑ p ∈ range (2 ^ K), a p = ∑ k ∈ range K, ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), a p := by
  induction K with
  | zero => simp [a, Nat.not_prime_zero]
  | succ K ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos (by omega))]

/-- The partial sums of Brun's series up to `2^K` are at most `115272`. -/
lemma sum_range_two_pow_le (K : ℕ) : ∑ p ∈ range (2 ^ K), a p ≤ 115272 := by
  rw [sum_range_two_pow_eq]
  calc ∑ k ∈ range K, ∑ p ∈ Ico (2 ^ k) (2 ^ (k + 1)), a p
      ≤ ∑ k ∈ range K, (57600 / ((k : ℝ) + 1) ^ 2 + 18 * (3 / 4) ^ k) :=
        sum_le_sum fun k _ => (sum_block_le k).trans (twinCount_div_le k)
    _ = 57600 * ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 +
          18 * ∑ k ∈ range K, ((3 : ℝ) / 4) ^ k := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [mul_one_div]
    _ ≤ 57600 * 2 + 18 * 4 := by
        have h1 := sum_inv_succ_sq_le K
        have h2 := sum_geom_le K
        linarith
    _ = 115272 := by norm_num

/-- The partial sums of Brun's series are bounded by `115272`. -/
lemma sum_range_le (n : ℕ) : ∑ p ∈ range n, a p ≤ 115272 :=
  (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.lt_two_pow_self).le)
    (fun p _ _ => a_nonneg p)).trans (sum_range_two_pow_le n)

/-- **Brun's theorem** (1919): the sum of the reciprocals of the twin primes converges. -/
theorem summable_twin_reciprocals : Summable a :=
  summable_of_sum_range_le a_nonneg sum_range_le

/-- Brun's constant `∑_{p, p+2 prime} 1/p` (here counting each pair once, by its smaller member)
is at most `115272`. -/
theorem tsum_le : ∑' p, a p ≤ 115272 :=
  Real.tsum_le_of_sum_range_le a_nonneg sum_range_le

end BrunSum
