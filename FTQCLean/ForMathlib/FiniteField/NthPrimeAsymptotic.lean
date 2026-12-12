/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.PrimeNumberTheorem

/-!
# The `n`-th prime: `p_n ~ n log n`

From the prime number theorem `π(N) log N / N → 1`
(`ElementaryPNT.tendsto_primeCounting_mul_log_div`) we derive the asymptotic
of the `n`-th prime `p_n = Nat.nth Nat.Prime n` (indexed from `p_0 = 2`).

## Main results

* `ElementaryPNT.primeCounting_nth`: `π(p_n) = n + 1`.
* `ElementaryPNT.tendsto_log_succ_div_log_nth`: `log (n + 1) / log p_n → 1`.
* `ElementaryPNT.tendsto_nth_prime_div`: `p_n / (n log n) → 1`.
-/

open Finset Real Filter Topology
open Nat (nth)

namespace ElementaryPNT

lemma primeCounting_nth (n : ℕ) : Nat.primeCounting (nth Nat.Prime n) = n + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n

lemma tendsto_nth : Tendsto (nth Nat.Prime) atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

lemma tendsto_nth_real : Tendsto (fun n => (nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_nth

lemma tendsto_succ_mul_log_div :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (nth Nat.Prime n) / nth Nat.Prime n)
      atTop (𝓝 1) := by
  refine (tendsto_primeCounting_mul_log_div.comp tendsto_nth).congr fun n => ?_
  simp [Function.comp, primeCounting_nth]

lemma tendsto_log_succ_div_log_nth :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log (nth Nat.Prime n)) atTop (𝓝 1) := by
  have hL : Tendsto (fun n => Real.log (nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_nth_real
  have hlg : Tendsto (fun n : ℕ =>
      Real.log (((n : ℝ) + 1) * Real.log (nth Nat.Prime n) / nth Nat.Prime n)) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp tendsto_succ_mul_log_div
    rwa [Real.log_one] at this
  have hd : Tendsto (fun n => Real.log (Real.log (nth Nat.Prime n : ℝ)) /
      Real.log (nth Nat.Prime n)) atTop (𝓝 0) := by
    have := (tendsto_log_div_rpow (r := 1) one_pos).comp hL
    simp only [Real.rpow_one] at this
    exact this
  have he := hlg.mul (tendsto_inv_atTop_zero.comp hL)
  rw [zero_mul] at he
  have h := (he.sub hd).add_const 1
  rw [sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have hP : (0 : ℝ) < nth Nat.Prime n := by
    by_contra h0
    push Not at h0
    have : (nth Nat.Prime n : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hn
    exact lt_irrefl _ hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  simp only [Function.comp]
  rw [Real.log_div (by positivity) hP.ne', Real.log_mul hn1.ne' hn.ne']
  field_simp
  ring

lemma tendsto_log_succ_div_log :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_add 1
  have h2 : Tendsto (fun n : ℕ => Real.log (1 + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at this
  have h3 := (h2.mul (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hn))).const_add 1
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn0
  simp only [Function.comp]
  have : (n : ℝ) + 1 = n * (1 + (n : ℝ)⁻¹) := by field_simp
  rw [this, Real.log_mul (by positivity) (by positivity)]
  field_simp

/-- **The `n`-th prime asymptotic** `p_n ~ n log n` (with `p_0 = 2`). -/
theorem tendsto_nth_prime_div :
    Tendsto (fun n : ℕ => (nth Nat.Prime n : ℝ) / (n * Real.log n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := tendsto_succ_mul_log_div.inv₀ one_ne_zero
  have h2 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_add 1
  have h3 := tendsto_log_succ_div_log_nth.inv₀ one_ne_zero
  have h := ((h1.mul h2).mul h3).mul tendsto_log_succ_div_log
  simp only [inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn0
  have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hp2 : (2 : ℝ) ≤ nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hlp : 0 < Real.log (nth Nat.Prime n : ℝ) := Real.log_pos (by linarith)
  have hn0' : (0 : ℝ) < n := by linarith
  field_simp

end ElementaryPNT
