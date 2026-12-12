/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryPNT2

/-!
# The Mertens function is `o(x)`

From the prime number theorem `ψ(x) = x + o(x)` (`ElementaryPNT.eventually_abs_R_le`) we deduce
Landau's theorem `M(N) = ∑_{n ≤ N} μ(n) = o(N)`.

Proof: `μ log = -(μ * Λ)`, so `∑_{n ≤ N} μ(n) log n = -∑_{d ≤ N} μ(d) ψ(N/d)`. Writing
`ψ(y) = y + R(y)` with `|R(y)| ≤ ε y + 6Y`, the main term is `N ∑ μ(d)/d = O(N)` and the error is
`≤ ε N (1 + log N) + 6 Y N`. Finally `M(N) log N - ∑ μ(n) log n = ∑ μ(n) log(N/n) = O(N)`.

## Main results

* `ElementaryPNT.pmul_moebius_log`: `μ log = -(μ * Λ)`.
* `ElementaryPNT.sum_moebius_log`: `∑_{n ≤ N} μ(n) log n = -∑_{d ≤ N} μ(d) ψ(N/d)`.
* `ElementaryPNT.abs_mertens_mul_log_le`: `|M(N)| log N ≤ 2N + ε N (1 + log N) + 6 Y N`.
* `ElementaryPNT.tendsto_sum_moebius_div`: `M(N) / N → 0`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev

namespace ElementaryPNT

/-- `μ log = -(μ * Λ)`. -/
lemma pmul_moebius_log :
    pmul (μ : ArithmeticFunction ℝ) log = -((μ : ArithmeticFunction ℝ) * Λ) := by
  have h : (ζ : ArithmeticFunction ℝ) * pmul (μ : ArithmeticFunction ℝ) log = -Λ := by
    ext n
    rw [coe_zeta_mul_apply, ArithmeticFunction.neg_apply, ← sum_moebius_mul_log_eq]
    simp [pmul_apply]
  calc pmul (μ : ArithmeticFunction ℝ) log
      = ((μ : ArithmeticFunction ℝ) * ζ) * pmul (μ : ArithmeticFunction ℝ) log := by
        rw [coe_moebius_mul_coe_zeta, one_mul]
    _ = -((μ : ArithmeticFunction ℝ) * Λ) := by rw [mul_assoc, h, mul_neg]

lemma sum_moebius_log (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n = -∑ d ∈ Ioc 0 N, (μ d : ℝ) * ψ ((N : ℝ) / d) := by
  have h1 : ∀ n, (μ n : ℝ) * Real.log n = (-((μ : ArithmeticFunction ℝ) * Λ)) n := by
    intro n
    rw [← pmul_moebius_log, pmul_apply, log_apply, intCoe_apply]
  simp_rw [h1, ArithmeticFunction.neg_apply, mul_apply, intCoe_apply, sum_neg_distrib]
  rw [sum_conv (fun a b => (μ a : ℝ) * Λ b) N]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, psi_floor, floor_div, Nat.floor_natCast]
  simp [Chebyshev.psi]

lemma abs_R_le_add {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ u : ℝ, 1 ≤ u → |R u| ≤ ε * u + 6 * Y := by
  obtain ⟨y₁, hy₁⟩ := eventually_abs_R_le hε
  refine ⟨max y₁ 1, le_max_right _ _, fun u hu => ?_⟩
  by_cases h : y₁ ≤ u
  · have := hy₁ u h
    have : 0 ≤ max y₁ 1 := by positivity
    linarith
  · push Not at h
    have := abs_R_le hu
    have : u ≤ max y₁ 1 := h.le.trans (le_max_left _ _)
    nlinarith

lemma sum_inv_le (N : ℕ) : ∑ d ∈ Ioc 0 N, (1 : ℝ) / d ≤ 1 + Real.log N := by
  rw [← ElementaryEstimates.harmonic_eq]
  exact_mod_cast harmonic_le_one_add_log N

/-- The main estimate: `|M(N)| log N ≤ 2N + ε N (1 + log N) + 6 Y N`. -/
lemma abs_mertens_mul_log_le {ε Y : ℝ} (hε : 0 < ε)
    (hR : ∀ u : ℝ, 1 ≤ u → |R u| ≤ ε * u + 6 * Y) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, (μ n : ℝ)| * Real.log N ≤
      2 * N + ε * N * (1 + Real.log N) + 6 * Y * N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  -- `M log N = ∑ μ log n + ∑ μ log(N/n)`
  have hsplit : (∑ n ∈ Ioc 0 N, (μ n : ℝ)) * Real.log N =
      ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n +
        ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log ((N : ℝ) / n) := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
    have hNn : (N : ℝ) ≠ 0 := by
      have := (mem_Ioc.mp hn); exact_mod_cast (by omega : N ≠ 0)
    rw [Real.log_div hNn hn0]
    ring
  have hB : |∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log ((N : ℝ) / n)| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn => ?_).trans
      (SelbergSymmetry.sum_log_div_le N))
    have h1 := SelbergSymmetry.one_le_div hn
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg h1)]
    have := ElementaryEstimates.abs_moebius_le n
    have := Real.log_nonneg h1
    nlinarith
  have hA : ∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log n =
      -((N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d) -
        ∑ d ∈ Ioc 0 N, (μ d : ℝ) * R ((N : ℝ) / d) := by
    rw [sum_moebius_log, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [R]
    ring
  have hM := ElementaryEstimates.abs_sum_moebius_div_le N
  have hC : |∑ d ∈ Ioc 0 N, (μ d : ℝ) * R ((N : ℝ) / d)| ≤
      ε * N * (1 + Real.log N) + 6 * Y * N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * R ((N : ℝ) / d)|
        ≤ ∑ d ∈ Ioc 0 N, (ε * N * (1 / (d : ℝ)) + 6 * Y) := by
          refine sum_le_sum fun d hd => ?_
          have h1 := SelbergSymmetry.one_le_div hd
          rw [abs_mul]
          have hm := ElementaryEstimates.abs_moebius_le d
          have hr := hR _ h1
          have : |(μ d : ℝ)| * |R ((N : ℝ) / d)| ≤ |R ((N : ℝ) / d)| :=
            mul_le_of_le_one_left (abs_nonneg _) hm
          have e : ε * ((N : ℝ) / d) = ε * N * (1 / (d : ℝ)) := by ring
          linarith
      _ = ε * N * ∑ d ∈ Ioc 0 N, (1 : ℝ) / d + 6 * Y * N := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
          ring
      _ ≤ ε * N * (1 + Real.log N) + 6 * Y * N := by
          have := sum_inv_le N
          have : 0 ≤ ε * N := by positivity
          nlinarith
  have hNM : |(N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d| ≤ N := by
    rw [abs_mul, abs_of_nonneg hN0]
    nlinarith
  rw [← abs_of_nonneg hlogN, ← abs_mul, abs_of_nonneg hlogN, hsplit, hA]
  have := abs_add_le (-((N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d) -
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) * R ((N : ℝ) / d))
    (∑ n ∈ Ioc 0 N, (μ n : ℝ) * Real.log ((N : ℝ) / n))
  have := abs_sub (-((N : ℝ) * ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d))
    (∑ d ∈ Ioc 0 N, (μ d : ℝ) * R ((N : ℝ) / d))
  rw [abs_neg] at this
  linarith

/-- **Landau's theorem** (`M(x) = o(x)`), deduced from the prime number theorem:
`(∑_{n ≤ N} μ(n)) / N → 0`. -/
theorem tendsto_sum_moebius_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (μ n : ℝ)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY, hR⟩ := abs_R_le_add (half_pos hε)
  set K := 4 * (2 + ε / 2 + 6 * Y) / ε with hK
  refine ⟨⌈Real.exp (K + 1)⌉₊, fun N hN => ?_⟩
  have hN' : Real.exp (K + 1) ≤ N := (Nat.ceil_le).1 hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN'
  have hlog : K + 1 ≤ Real.log N := by
    rw [← Real.log_exp (K + 1)]
    exact Real.log_le_log (Real.exp_pos _) hN'
  have hK0 : 0 < K := by positivity
  have hlogpos : 0 < Real.log N := by linarith
  have h := abs_mertens_mul_log_le (half_pos hε) hR N
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  -- `|M| log N ≤ N (2 + ε/2 + 6Y) + (ε/2) N log N < ε N log N`
  have hKe : K * ε = 4 * (2 + ε / 2 + 6 * Y) := by rw [hK]; field_simp
  have h2 : (2 + ε / 2 + 6 * Y) * N < ε / 2 * N * Real.log N := by
    have : (2 + ε / 2 + 6 * Y) * 4 < ε * Real.log N * 2 := by nlinarith
    nlinarith
  have h3 : |∑ n ∈ Ioc 0 N, (μ n : ℝ)| * Real.log N < ε * N * Real.log N := by nlinarith
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_right hc hlogpos.le
  linarith

end ElementaryPNT
