/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.NthPrimeAsymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-!
# Normalized prime gaps: `liminf ≤ 1 ≤ limsup`

From `p_n ~ n log n` (`ElementaryPNT.tendsto_nth_prime_div`) we show that the normalized gap
`(p_{n+1} - p_n) / log p_n` is infinitely often below `1 + ε` and infinitely often above
`1 - ε`: the average gap between consecutive primes near `x` is `log x`.

## Main results

* `PrimeGaps.frequently_gap_lt`: `∃ᶠ n, p_{n+1} - p_n < (1 + ε) log p_n`.
* `PrimeGaps.frequently_gap_gt`: `∃ᶠ n, p_{n+1} - p_n > (1 - ε) log p_n`.
-/

open Finset Real Filter Topology
open Nat (nth)

namespace PrimeGaps

/-- The `k`-th prime as a real number (`P 0 = 2`). -/
noncomputable def P (k : ℕ) : ℝ := nth Nat.Prime k

lemma P_sub (n₀ m : ℕ) (h : n₀ ≤ m) :
    P m - P n₀ = ∑ k ∈ Ico n₀ m, (P (k + 1) - P k) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top hm, ← ih]; ring

lemma succ_le_P (k : ℕ) : (k : ℝ) + 1 ≤ P k := by
  have h : k + nth Nat.Prime 0 ≤ nth Nat.Prime (k + 0) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat k 0
  rw [add_zero, Nat.nth_prime_zero_eq_two] at h
  unfold P
  exact_mod_cast (by omega : k + 1 ≤ nth Nat.Prime k)

lemma P_nonneg (k : ℕ) : 0 ≤ P k := by
  have := succ_le_P k
  linarith [k.cast_nonneg (α := ℝ)]

lemma log_factorial_ge (m : ℕ) : (m : ℝ) * Real.log m - m ≤ Real.log m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at this
  linarith

lemma sum_Ico_log (n₀ m : ℕ) (h : n₀ ≤ m) :
    ∑ k ∈ Ico n₀ m, Real.log ((k : ℝ) + 1) = Real.log m.factorial - Real.log n₀.factorial := by
  rw [← Real.sum_log_add_one_eq_log_factorial, ← Real.sum_log_add_one_eq_log_factorial,
    ← sum_range_add_sum_Ico _ h]
  ring

lemma lower_alg {ε L M C F Q : ℝ} (hε : 0 < ε) (hL : 0 < L) (hM : 0 < M)
    (h1 : (1 + ε) * (F - C) ≤ Q) (h2 : M * L - M ≤ F) :
    (1 + ε) * (1 - 1 / L - C / (M * L)) ≤ Q / (M * L) := by
  rw [le_div_iff₀ (by positivity)]
  have : (1 + ε) * (1 - 1 / L - C / (M * L)) * (M * L) = (1 + ε) * (M * L - M - C) := by
    field_simp
  rw [this]
  nlinarith

/-- **Small prime gaps**: for every `ε > 0` there are infinitely many `n` with
`p_{n+1} - p_n < (1 + ε) log p_n`, i.e. `liminf (p_{n+1} - p_n) / log p_n ≤ 1`. -/
theorem frequently_gap_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, P (n + 1) - P n < (1 + ε) * Real.log (P n) := by
  by_contra h
  rw [Filter.not_frequently] at h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  set C := Real.log n₀.factorial
  have hsum : ∀ m ≥ n₀, (1 + ε) * (Real.log m.factorial - C) ≤ P m := by
    intro m hm
    have h1 : ∑ k ∈ Ico n₀ m, (1 + ε) * Real.log ((k : ℝ) + 1) ≤ P m - P n₀ := by
      rw [P_sub n₀ m hm]
      refine sum_le_sum fun k hk => ?_
      have hg := not_lt.1 (hn₀ k (mem_Ico.1 hk).1)
      have hl : Real.log ((k : ℝ) + 1) ≤ Real.log (P k) :=
        Real.log_le_log (by positivity) (succ_le_P k)
      nlinarith
    rw [← mul_sum, sum_Ico_log n₀ m hm] at h1
    linarith [P_nonneg n₀]
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := tendsto_log_atTop.comp hn
  have hR : Tendsto (fun m : ℕ => (1 + ε) * (1 - 1 / Real.log m - C / (m * Real.log m)))
      atTop (𝓝 ((1 + ε) * (1 - 0 - 0))) := by
    refine tendsto_const_nhds.mul ((tendsto_const_nhds.sub ?_).sub ?_)
    · simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hL
    · exact tendsto_const_nhds.div_atTop (hn.atTop_mul_atTop₀ hL)
  have hP : Tendsto (fun n : ℕ => P n / (n * Real.log n)) atTop (𝓝 1) :=
    ElementaryPNT.tendsto_nth_prime_div
  have e1 := hP.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))
  have e2 := hR.eventually (lt_mem_nhds (show 1 + ε / 2 < (1 + ε) * (1 - 0 - 0) by linarith))
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
    (e1.and (e2.and ((eventually_ge_atTop n₀).and (eventually_gt_atTop 1)))).exists
  have hm0 : (1 : ℝ) < m := by exact_mod_cast hm4
  have := lower_alg hε (Real.log_pos hm0) (by linarith) (hsum m hm3) (log_factorial_ge m)
  linarith

/-- **Large prime gaps**: for every `0 < ε < 1` there are infinitely many `n` with
`p_{n+1} - p_n > (1 - ε) log p_n`, i.e. `limsup (p_{n+1} - p_n) / log p_n ≥ 1`. -/
theorem frequently_gap_gt {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ᶠ n in atTop, (1 - ε) * Real.log (P n) < P (n + 1) - P n := by
  by_contra h
  rw [Filter.not_frequently] at h
  have hlog : ∀ᶠ k in atTop, Real.log (P k) ≤ (1 + ε) * Real.log ((k : ℝ) + 1) := by
    have := ElementaryPNT.tendsto_log_succ_div_log_nth.eventually
      (lt_mem_nhds (show 1 / (1 + ε) < 1 by rw [div_lt_one (by linarith)]; linarith))
    filter_upwards [this] with k hk
    have h2 : (2 : ℝ) ≤ P k := by
      unfold P
      exact_mod_cast (Nat.prime_nth_prime k).two_le
    have hl : 0 < Real.log (P k) := Real.log_pos (by linarith)
    change _ < Real.log _ / Real.log (P k) at hk
    rw [lt_div_iff₀ hl, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hk
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.and hlog)
  have hb : ∀ m ≥ n₀, P m ≤ P n₀ + (1 - ε ^ 2) * (m * Real.log m) := by
    intro m hm
    have hlm : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    have hs : P m - P n₀ ≤ ∑ _k ∈ Ico n₀ m, (1 - ε ^ 2) * Real.log m := by
      rw [P_sub n₀ m hm]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h1, h2⟩ := hn₀ k (mem_Ico.1 hk).1
      have h1 := not_lt.1 h1
      have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast (mem_Ico.1 hk).2
      have hl : Real.log ((k : ℝ) + 1) ≤ Real.log m := Real.log_le_log (by positivity) hkm
      calc P (k + 1) - P k ≤ (1 - ε) * Real.log (P k) := h1
        _ ≤ (1 - ε) * ((1 + ε) * Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (1 - ε ^ 2) * Real.log ((k : ℝ) + 1) := by ring
        _ ≤ (1 - ε ^ 2) * Real.log m := mul_le_mul_of_nonneg_left hl (by nlinarith)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hs
    have hc : ((m - n₀ : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m n₀
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - ε ^ 2) hlm)
    nlinarith
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := tendsto_log_atTop.comp hn
  have hR : Tendsto (fun m : ℕ => P n₀ / (m * Real.log m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.atTop_mul_atTop₀ hL)
  have hP : Tendsto (fun n : ℕ => P n / (n * Real.log n)) atTop (𝓝 1) :=
    ElementaryPNT.tendsto_nth_prime_div
  have hε2 : 0 < ε ^ 2 := by positivity
  have e1 := hP.eventually (lt_mem_nhds (show 1 - ε ^ 2 / 2 < (1 : ℝ) by linarith))
  have e2 := hR.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by linarith))
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
    (e1.and (e2.and ((eventually_ge_atTop n₀).and (eventually_gt_atTop 1)))).exists
  have hm0 : (1 : ℝ) < m := by exact_mod_cast hm4
  have hML : 0 < (m : ℝ) * Real.log m := mul_pos (by linarith) (Real.log_pos hm0)
  have := hb m hm3
  rw [lt_div_iff₀ hML] at hm1
  rw [div_lt_iff₀ hML] at hm2
  nlinarith

end PrimeGaps
