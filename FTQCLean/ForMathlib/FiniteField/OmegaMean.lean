/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensConstant
import FTQCLean.ForMathlib.FiniteField.HardyRamanujan
import FTQCLean.ForMathlib.FiniteField.DickmanInterval

/-!
# The mean of `ω(n)` with the Meissel–Mertens constant

`∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋` lies between `N ∑_{p ≤ N} 1/p - π(N)` and `N ∑_{p ≤ N} 1/p`.
With `∑_{p ≤ N} 1/p = log log N + B + o(1)` (`Mertens.exists_meissel_mertens`) and `π(N) = o(N)`:
`(1/N) ∑_{n ≤ N} ω(n) = log log N + B + o(1)`.

## Main results

* `HardyRamanujan.sum_ω_bounds_pi`: `N P(N) - π(N) ≤ ∑_{n ≤ N} ω(n) ≤ N P(N)`.
* `HardyRamanujan.exists_tendsto_mean_ω`: `(1/N) ∑ ω(n) - log log N → B`.
* `HardyRamanujan.tendsto_mean_ω_div`: `(1/N) ∑ ω(n) ~ log log N`.
-/

open Finset Real Filter Topology

namespace HardyRamanujan

lemma sum_ω_bounds_pi (N : ℕ) :
    (N : ℝ) * Mertens.P N - Nat.primeCounting N ≤ ∑ n ∈ Ioc 0 N, (ω n : ℝ) ∧
      ∑ n ∈ Ioc 0 N, (ω n : ℝ) ≤ N * Mertens.P N := by
  rw [sum_ω, Mertens.P, mul_sum]
  have hc : (#(Nat.primesLE N) : ℝ) = Nat.primeCounting N := by
    rw [Nat.primesLE_card_eq_primeCounting]
  constructor
  · have : ∑ p ∈ Nat.primesLE N, ((N : ℝ) * (1 / (p : ℝ)) - 1) ≤
        ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have := div_ge N p (Nat.mem_primesLE.1 hp).2.pos
      have e : (N : ℝ) * (1 / (p : ℝ)) = N / p := by ring
      linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hc] at this
    linarith
  · refine sum_le_sum fun p _ => ?_
    have e : (N : ℝ) * (1 / (p : ℝ)) = N / p := by ring
    rw [e]
    exact Nat.cast_div_le

/-- **The mean of `ω`**: `(1/N) ∑_{n ≤ N} ω(n) = log log N + B + o(1)`, where `B` is the
Meissel–Mertens constant. -/
theorem exists_tendsto_mean_ω : ∃ B : ℝ,
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (ω n : ℝ)) / N - Real.log (Real.log N)) atTop
      (𝓝 B) := by
  obtain ⟨B, hB, -⟩ := Mertens.exists_meissel_mertens
  refine ⟨B, ?_⟩
  have hlow := hB.sub Dickman.tendsto_primeCounting_div
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hB ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨h1, h2⟩ := sum_ω_bounds_pi N
    simp only [Mertens.u]
  · have : Mertens.P N - (Nat.primeCounting N : ℝ) / N ≤ (∑ n ∈ Ioc 0 N, (ω n : ℝ)) / N := by
      rw [le_div_iff₀ hN0]
      have e : (Mertens.P N - (Nat.primeCounting N : ℝ) / N) * N =
          N * Mertens.P N - Nat.primeCounting N := by field_simp
      linarith
    linarith
  · have : (∑ n ∈ Ioc 0 N, (ω n : ℝ)) / N ≤ Mertens.P N := by
      rw [div_le_iff₀ hN0]; linarith
    linarith

/-- In particular `(1/N) ∑_{n ≤ N} ω(n) ~ log log N`. -/
theorem tendsto_mean_ω_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (ω n : ℝ)) / N / Real.log (Real.log N)) atTop
      (𝓝 1) := by
  obtain ⟨B, hB⟩ := exists_tendsto_mean_ω
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (hB.mul (tendsto_inv_atTop_zero.comp hLL)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hLL.eventually_gt_atTop 0] with N hN
  simp only [Function.comp] at hN ⊢
  field_simp
  ring

end HardyRamanujan
