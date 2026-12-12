/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensSecond

/-!
# Mertens' theorem on intervals

From Mertens' first theorem `|∑_{p ≤ n} log p / p - log n| ≤ 3` and partial summation
(`Mertens.abel`), for `2 ≤ M ≤ N`:
`|∑_{M < p ≤ N} 1/p - (log log N - log log M)| ≤ 10 / log M`.
The error tends to `0` as `M → ∞`, unlike the `O(1)` of `Mertens.abs_sum_inv_sub_log_log_le`.

## Main results

* `Mertens.abs_P_sub_le`: the interval bound.
* `Mertens.tendsto_P_sub_P_rpow`: `∑_{N^a < p ≤ N} 1/p → log (1/a)` for `0 < a ≤ 1`.
-/

open Finset Real Nat Filter Topology

namespace Mertens

lemma tele_Ico (g : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Ico M N, (g (n + 1) - g n) = g N - g M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, ih]
    ring

/-- **Mertens' theorem on intervals**: for `2 ≤ M ≤ N`,
`|∑_{M < p ≤ N} 1/p - (log log N - log log M)| ≤ 10 / log M`. -/
theorem abs_P_sub_le {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    |P N - P M - (Real.log (Real.log N) - Real.log (Real.log M))| ≤ 10 / Real.log M := by
  have hL := Real.log_two_gt_d9
  have hlM : 0 < Real.log M :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_pos_of_two_le hM)
  have hlMN : Real.log M ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMN)
  have hlN : 0 < Real.log N := by linarith
  set R : ℕ → ℝ := fun n => A n - Real.log n with hR
  have hRb : ∀ n, 1 ≤ n → |R n| ≤ 3 := fun n hn => abs_sum_log_div_sub_log_le n hn
  set d : ℕ → ℝ := fun n => 1 / Real.log n - 1 / Real.log (n + 1) with hd
  have hd0 : ∀ n ∈ Ico M N, 0 ≤ d n := by
    intro n hn
    rw [mem_Ico] at hn
    have hx : 0 < Real.log n :=
      lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_pos_of_two_le (hM.trans hn.1))
    simp only [hd, sub_nonneg]
    exact one_div_le_one_div_of_le hx (log_lt_log_succ (hM.trans hn.1)).le
  have hdsum : ∑ n ∈ Ico M N, d n = 1 / Real.log M - 1 / Real.log N := by
    have := tele_Ico (fun n => -(1 / Real.log n)) hMN
    simp only [Nat.cast_add, Nat.cast_one] at this
    have e : ∑ n ∈ Ico M N, d n =
        ∑ n ∈ Ico M N, (-(1 / Real.log ((n : ℝ) + 1)) - -(1 / Real.log n)) :=
      sum_congr rfl fun n _ => by simp only [hd]; ring
    rw [e, this]
    ring
  have hdsum_le : ∑ n ∈ Ico M N, d n ≤ 1 / Real.log M := by
    rw [hdsum]; have : 0 < 1 / Real.log N := by positivity
    linarith
  have hdsum0 : 0 ≤ ∑ n ∈ Ico M N, d n := sum_nonneg hd0
  have hE : |∑ n ∈ Ico M N, R n * d n| ≤ 3 / Real.log M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ico M N, |R n * d n| ≤ ∑ n ∈ Ico M N, 3 * d n := by
          refine sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_of_nonneg (hd0 n hn)]
          have := hRb n (by rw [mem_Ico] at hn; omega)
          exact mul_le_mul_of_nonneg_right this (hd0 n hn)
      _ = 3 * ∑ n ∈ Ico M N, d n := by rw [mul_sum]
      _ ≤ 3 * (1 / Real.log M) := by gcongr
      _ = 3 / Real.log M := by ring
  have ht := tele_Ico (fun n => Real.log (Real.log n)) hMN
  simp only [Nat.cast_add, Nat.cast_one] at ht
  have hMl : Real.log (Real.log N) - Real.log (Real.log M) - 1 / 2 * (1 / Real.log M) ≤
      ∑ n ∈ Ico M N, Real.log n * d n := by
    have : ∑ n ∈ Ico M N, (Real.log (Real.log (n + 1)) - Real.log (Real.log n) - 1 / 2 * d n)
        ≤ ∑ n ∈ Ico M N, Real.log n * d n :=
      sum_le_sum fun n hn => (term_bounds (hM.trans (mem_Ico.1 hn).1)).1
    rw [sum_sub_distrib, ht, ← mul_sum] at this
    nlinarith
  have hMu : ∑ n ∈ Ico M N, Real.log n * d n ≤ Real.log (Real.log N) - Real.log (Real.log M) := by
    rw [← ht]
    exact sum_le_sum fun n hn => (term_bounds (hM.trans (mem_Ico.1 hn).1)).2
  have hsplit : P N - P M = A N / Real.log N - A M / Real.log M +
      (∑ n ∈ Ico M N, Real.log n * d n + ∑ n ∈ Ico M N, R n * d n) := by
    rw [abel N (hM.trans hMN), abel M hM, ← sum_Ico_consecutive _ hM hMN, ← sum_add_distrib]
    have : ∑ n ∈ Ico M N, A n * (1 / Real.log n - 1 / Real.log (n + 1)) =
        ∑ n ∈ Ico M N, (Real.log n * d n + R n * d n) :=
      sum_congr rfl fun n _ => by simp only [hR, hd]; ring
    rw [this]
    ring
  have hRN := hRb N (by omega)
  have hRM := hRb M (by omega)
  have hb1 : |A N / Real.log N - A M / Real.log M| ≤ 6 / Real.log M := by
    have e1 : A N / Real.log N = 1 + R N / Real.log N := by
      simp only [hR]; field_simp; ring
    have e2 : A M / Real.log M = 1 + R M / Real.log M := by
      simp only [hR]; field_simp; ring
    rw [e1, e2]
    have h1 : |R N / Real.log N| ≤ 3 / Real.log M := by
      rw [abs_div, abs_of_pos hlN]
      calc |R N| / Real.log N ≤ 3 / Real.log N := by gcongr
        _ ≤ 3 / Real.log M := by gcongr
    have h2 : |R M / Real.log M| ≤ 3 / Real.log M := by
      rw [abs_div, abs_of_pos hlM]
      gcongr
    calc |1 + R N / Real.log N - (1 + R M / Real.log M)|
        = |R N / Real.log N - R M / Real.log M| := by ring_nf
      _ ≤ |R N / Real.log N| + |R M / Real.log M| := abs_sub _ _
      _ ≤ 3 / Real.log M + 3 / Real.log M := add_le_add h1 h2
      _ = 6 / Real.log M := by ring
  rw [hsplit]
  have hhalf : 1 / 2 * (1 / Real.log M) = 1 / 2 / Real.log M := by ring
  rw [abs_le] at hb1 hE ⊢
  have e3 : 10 / Real.log M = 6 / Real.log M + 3 / Real.log M + 1 / Real.log M := by ring
  have e4 : 1 / 2 / Real.log M ≤ 1 / Real.log M := by gcongr; norm_num
  constructor <;> nlinarith

/-- `∑_{N^a < p ≤ N} 1/p → log (1/a)` for `0 < a ≤ 1`. -/
theorem tendsto_P_sub_P_rpow {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun N : ℕ => P N - P ⌊(N : ℝ) ^ a⌋₊) atTop (𝓝 (Real.log (1 / a))) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogN := tendsto_log_atTop.comp hn
  have hNa : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop := (tendsto_rpow_atTop ha).comp hn
  have hM : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ a⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hNa
  have hlogM : Tendsto (fun N : ℕ => Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (hn.comp hM)
  -- `log M / (a log N) → 1`
  have hratio : Tendsto (fun N : ℕ => Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) / (a * Real.log N)) atTop
      (𝓝 1) := by
    have hlow : Tendsto (fun N : ℕ => 1 - Real.log 2 / a * (Real.log N)⁻¹) atTop (𝓝 1) := by
      have := ((tendsto_inv_atTop_zero.comp hlogN).const_mul (Real.log 2 / a)).const_sub 1
      rw [mul_zero, sub_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hNa.eventually_ge_atTop 2, hlogN.eventually_gt_atTop 0] with N h2 hl
      have hN0 : (0 : ℝ) < N := by
        by_contra h
        push Not at h
        have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        simp only [Function.comp, this, Real.log_zero] at hl
        exact lt_irrefl _ hl
      have hge : (N : ℝ) ^ a / 2 ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ a); linarith
      have hlM : a * Real.log N - Real.log 2 ≤ Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by
        have := Real.log_le_log (by positivity) hge
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0] at this
        exact this
      simp only [Function.comp] at hl
      rw [le_div_iff₀ (by positivity)]
      have e : (1 - Real.log 2 / a * (Real.log N)⁻¹) * (a * Real.log N) =
          a * Real.log N - Real.log 2 := by field_simp
      linarith
    · filter_upwards [hNa.eventually_ge_atTop 2, hlogN.eventually_gt_atTop 0] with N h2 hl
      have hN0 : (0 : ℝ) < N := by
        by_contra h
        push Not at h
        have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        simp only [Function.comp, this, Real.log_zero] at hl
        exact lt_irrefl _ hl
      have hM1 : (1 : ℝ) ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by
        have : 1 ≤ ⌊(N : ℝ) ^ a⌋₊ := Nat.le_floor (by push_cast; linarith)
        exact_mod_cast this
      have hlM : Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ a * Real.log N := by
        have := Real.log_le_log (by linarith) (Nat.floor_le (by positivity) :
          (⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ (N : ℝ) ^ a)
        rwa [Real.log_rpow hN0] at this
      simp only [Function.comp] at hl
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hg : Tendsto (fun N : ℕ => Real.log (Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) / (a * Real.log N)))
      atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rwa [Real.log_one] at this
  have herr : Tendsto (fun N : ℕ => P N - P ⌊(N : ℝ) ^ a⌋₊ -
      (Real.log (Real.log N) - Real.log (Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ)))) atTop (𝓝 0) := by
    have h10 : Tendsto (fun N : ℕ => 10 / Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hlogM).const_mul 10
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ h10
    filter_upwards [hM.eventually_ge_atTop 2] with N h2
    have hMN : ⌊(N : ℝ) ^ a⌋₊ ≤ N := by
      refine Nat.floor_le_of_le ?_
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        simp [Real.zero_rpow ha.ne']
      · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h
        calc (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 ha1
          _ = N := Real.rpow_one _
    rw [Real.norm_eq_abs]
    exact abs_P_sub_le h2 hMN
  have hmain := (herr.add (hg.neg.const_add (Real.log (1 / a))))
  rw [neg_zero, add_zero, zero_add] at hmain
  refine hmain.congr' ?_
  filter_upwards [hM.eventually_ge_atTop 2, hlogN.eventually_gt_atTop 0] with N h2 hl
  simp only [Function.comp] at hl
  have hM2 : (2 : ℝ) ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by exact_mod_cast h2
  have hlM : 0 < Real.log (⌊(N : ℝ) ^ a⌋₊ : ℝ) := Real.log_pos (by linarith)
  rw [Real.log_div hlM.ne' (by positivity), Real.log_mul ha.ne' hl.ne', one_div, Real.log_inv]
  ring

end Mertens
