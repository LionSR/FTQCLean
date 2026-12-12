/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.LiouvilleSumLittleO

/-!
# `∑ λ(n)/n = 0`

From `λ = μ * 1_□` we get `∑_{n ≤ N} λ(n)/n = ∑_{k ≤ √N} k⁻² m(N/k²)` with
`m(y) = ∑_{n ≤ y} μ(n)/n`. Since `|m| ≤ 1` and `m(y) → 0`
(`ElementaryPNT.tendsto_sum_moebius_div_self`), dominated convergence gives
`∑_{n ≤ N} λ(n)/n → 0`.

## Main results

* `ElementaryPNT.sum_liouville_div`: `∑_{n ≤ N} λ(n)/n = ∑_{k ≤ √N} k⁻² m(N/k²)`.
* `ElementaryPNT.sum_filter_inv_sq_le`: `∑_{K < k ≤ s} k⁻² ≤ 1/K`.
* `ElementaryPNT.tendsto_sum_liouville_div_self`: `∑_{n ≤ N} λ(n)/n → 0`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ElementaryPNT

/-- `m(y) = ∑_{n ≤ y} μ(n)/n`. -/
noncomputable def mdiv (y : ℕ) : ℝ := ∑ n ∈ Ioc 0 y, (μ n : ℝ) / n

lemma sum_liouville_div (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (liouville n : ℝ) / n =
      ∑ k ∈ Ioc 0 (Nat.sqrt N), 1 / ((k : ℝ) * k) * mdiv (N / (k * k)) := by
  have h : ∀ n, (liouville n : ℝ) / n =
      ∑ x ∈ n.divisorsAntidiagonal, (sqInd x.1 : ℝ) / x.1 * ((μ x.2 : ℝ) / x.2) := by
    intro n
    rw [liouville_eq, mul_comm, mul_apply]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1]
    push_cast
    ring
  simp_rw [h]
  rw [sum_conv (fun a b => (sqInd a : ℝ) / a * ((μ b : ℝ) / b)) N]
  have h2 : ∀ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), (sqInd d : ℝ) / d * ((μ m : ℝ) / m) =
      (sqInd d : ℝ) * (1 / (d : ℝ) * mdiv (N / d)) := by
    intro d _
    rw [← mul_sum, mdiv]
    ring
  rw [sum_congr rfl h2, sum_sqInd_mul (fun d => 1 / (d : ℝ) * mdiv (N / d)) N]
  push_cast
  rfl

lemma sum_Ioc_inv_sq_le {K : ℕ} (hK : 1 ≤ K) :
    ∀ s, K ≤ s → ∑ k ∈ Ioc K s, 1 / ((k : ℝ) * k) ≤ 1 / K - 1 / s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have : 1 / (((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) ≤ 1 / (s : ℝ) - 1 / ((s + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hs0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_filter_inv_sq_le {K : ℕ} (hK : 1 ≤ K) (s : ℕ) :
    ∑ k ∈ Ioc 0 s with K < k, 1 / ((k : ℝ) * k) ≤ 1 / K := by
  have hsub : {k ∈ Ioc 0 s | K < k} ⊆ Ioc K (max s K) := by
    intro k hk
    simp only [mem_filter, mem_Ioc] at hk ⊢
    exact ⟨hk.2, hk.1.2.trans (le_max_left _ _)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have := sum_Ioc_inv_sq_le hK (max s K) (le_max_right _ _)
  have : (0 : ℝ) ≤ 1 / ((max s K : ℕ) : ℝ) := by positivity
  linarith

/-- **`∑ λ(n)/n = 0`**: `∑_{n ≤ N} λ(n)/n → 0`. -/
theorem tendsto_sum_liouville_div_self :
    Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, (liouville n : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℕ := ⌈4 / ε⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := Nat.succ_pos _
  have hKε : 4 / ε < K := by
    rw [hKdef]; push_cast; linarith [Nat.le_ceil (4 / ε)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK' : 1 / (K : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hε] at hKε
    rw [div_lt_iff₀ hKpos]
    linarith
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 tendsto_sum_moebius_div_self (ε / 4) (by positivity)
  refine ⟨n₀ * (K * K), fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, sum_liouville_div]
  have hterm : ∀ k ∈ Ioc 0 (Nat.sqrt N), |1 / ((k : ℝ) * k) * mdiv (N / (k * k))| ≤
      ε / 4 * (1 / ((k : ℝ) * k)) + (if K < k then 1 / ((k : ℝ) * k) else 0) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k * k))]
    split_ifs with hKk
    · have := ElementaryEstimates.abs_sum_moebius_div_le (N / (k * k))
      have : 0 ≤ ε / 4 * (1 / ((k : ℝ) * k)) := by positivity
      have : 1 / ((k : ℝ) * k) * |mdiv (N / (k * k))| ≤ 1 / ((k : ℝ) * k) :=
        mul_le_of_le_one_right (by positivity) (by assumption)
      linarith
    · push Not at hKk
      have hge : n₀ ≤ N / (k * k) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).1)]
        calc n₀ * (k * k) ≤ n₀ * (K * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hKk hKk)
          _ ≤ N := hN
      have h := hn₀ _ hge
      rw [Real.dist_eq, sub_zero] at h
      have : 1 / ((k : ℝ) * k) * |mdiv (N / (k * k))| ≤ 1 / ((k : ℝ) * k) * (ε / 4) :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
      linarith
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (sum_le_sum hterm).trans_lt ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  have h1 := sum_inv_sq_le (Nat.sqrt N)
  have h2 := sum_filter_inv_sq_le hK1 (Nat.sqrt N)
  nlinarith

end ElementaryPNT
