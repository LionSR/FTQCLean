/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.OmegaExcess
import FTQCLean.ForMathlib.FiniteField.HardyRamanujan

/-!
# The normal order of `ω(n)` and `Ω(n)` (Hardy–Ramanujan)

For any `ξ(N) → ∞`, all but `o(N)` integers `n ≤ N` satisfy
`|ω(n) - log log N| < ξ(N) √(log log N)`, and likewise for `Ω(n)`.

* `NormalOrder.tendsto_card_far_ω`: from Turán's inequality
  (`HardyRamanujan.card_far_mul_sq_le`);
* `NormalOrder.tendsto_card_far_Ω`: in addition, Markov's inequality for the excess `Ω - ω`,
  whose sum over `n ≤ N` is at most `N` (`OmegaExcess.sum_cardFactors_le`);
* `NormalOrder.tendsto_card_far_Ω_mul`: `Ω(n) = (1 + o(1)) log log N` for almost all `n ≤ N`.
-/

open Finset Real Filter Topology
open scoped ArithmeticFunction.Omega

namespace NormalOrder

lemma tendsto_loglog : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Hardy–Ramanujan normal order of `ω`**: if `ξ(N) → ∞`, then
`#{n ≤ N : |ω(n) - log log N| ≥ ξ(N) √(log log N)} / N → 0`. -/
theorem tendsto_card_far_ω {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atTop) :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | ξ N * Real.sqrt (Real.log (Real.log N)) ≤
      |(HardyRamanujan.ω n : ℝ) - Real.log (Real.log N)|} : ℝ) / N) atTop (𝓝 0) := by
  have hb : Tendsto (fun N => 135 / ξ N ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hξ)
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hb
  filter_upwards [eventually_ge_atTop 3, hξ.eventually_gt_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1] with N hN hξN hL
  set L := Real.log (Real.log N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht : 0 < ξ N * Real.sqrt L := mul_pos hξN (Real.sqrt_pos.2 (by linarith))
  have h := HardyRamanujan.card_far_mul_sq_le N hN ht
  have ht2 : (ξ N * Real.sqrt L) ^ 2 = ξ N ^ 2 * L := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  rw [ht2] at h
  rw [div_le_div_iff₀ hN0 (by positivity)]
  have h3 : N * (3 * L + 132) ≤ 135 * N * L := by nlinarith
  have h4 := h.trans h3
  have hL0 : 0 < L := by linarith
  have : (#{n ∈ Ioc 0 N | ξ N * Real.sqrt L ≤ |(HardyRamanujan.ω n : ℝ) - L|} : ℝ) * ξ N ^ 2 ≤
      135 * N := by
    have := (mul_le_mul_iff_left₀ hL0).1 (by linarith [h4] :
      (#{n ∈ Ioc 0 N | ξ N * Real.sqrt L ≤ |(HardyRamanujan.ω n : ℝ) - L|} : ℝ) * ξ N ^ 2 * L ≤
        135 * N * L)
    exact this
  linarith

lemma sum_excess_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((Ω n : ℝ) - HardyRamanujan.ω n) ≤ N := by
  have h := OmegaExcess.sum_cardFactors_le N
  rw [sum_sub_distrib]
  have e : ∀ n, (ArithmeticFunction.cardDistinctFactors n : ℝ) = HardyRamanujan.ω n := fun n => by
    rw [OmegaExcess.cardDistinctFactors_eq_card]; rfl
  simp only [e] at h
  linarith

lemma ω_le_Ω {N n : ℕ} (hn : n ∈ Ioc 0 N) : (HardyRamanujan.ω n : ℝ) ≤ Ω n := by
  rw [OmegaExcess.cardFactors_eq hn, OmegaExcess.cardDistinctFactors_eq_card]
  push_cast
  have : (0 : ℝ) ≤ OmegaExcess.excess N n := Nat.cast_nonneg _
  have e : (#n.primeFactors : ℝ) = HardyRamanujan.ω n := rfl
  linarith

/-- Markov's inequality for the excess `Ω - ω`. -/
lemma card_excess_le (N : ℕ) (t : ℝ) :
    (#{n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n} : ℝ) * t ≤ N := by
  refine le_trans ?_ (sum_excess_le N)
  rw [← nsmul_eq_mul, ← sum_const]
  calc ∑ _n ∈ {n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n}, t
      ≤ ∑ n ∈ {n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n},
          ((Ω n : ℝ) - HardyRamanujan.ω n) := sum_le_sum fun n hn => (mem_filter.1 hn).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ => by
        have := ω_le_Ω hn
        linarith

/-- **Normal order of `Ω`**: if `ξ(N) → ∞`, then
`#{n ≤ N : |Ω(n) - log log N| ≥ ξ(N) √(log log N)} / N → 0`. -/
theorem tendsto_card_far_Ω {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atTop) :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | ξ N * Real.sqrt (Real.log (Real.log N)) ≤
      |(Ω n : ℝ) - Real.log (Real.log N)|} : ℝ) / N) atTop (𝓝 0) := by
  have hξ2 : Tendsto (fun N => ξ N / 2) atTop atTop := hξ.atTop_div_const (by norm_num)
  have h1 := tendsto_card_far_ω hξ2
  have hs : Tendsto (fun N : ℕ => ξ N / 2 * Real.sqrt (Real.log (Real.log N))) atTop atTop :=
    hξ2.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp tendsto_loglog)
  have h2 : Tendsto (fun N : ℕ => 1 / (ξ N / 2 * Real.sqrt (Real.log (Real.log N)))) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop hs
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
    (by have := h1.add h2; rwa [add_zero] at this)
  filter_upwards [eventually_ge_atTop 1, hs.eventually_gt_atTop 0] with N hN ht
  set L := Real.log (Real.log N)
  set t := ξ N / 2 * Real.sqrt L
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {n ∈ Ioc 0 N | ξ N * Real.sqrt L ≤ |(Ω n : ℝ) - L|} ⊆
      {n ∈ Ioc 0 N | t ≤ |(HardyRamanujan.ω n : ℝ) - L|} ∪
        {n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    push Not at hc
    have h1 := hc.1 hn.1
    have h2 := hc.2 hn.1
    have h3 : |(Ω n : ℝ) - L| ≤ |(HardyRamanujan.ω n : ℝ) - L| +
        ((Ω n : ℝ) - HardyRamanujan.ω n) := by
      have := abs_sub_le (Ω n : ℝ) (HardyRamanujan.ω n) L
      have h0 := ω_le_Ω hn.1
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (Ω n : ℝ) - HardyRamanujan.ω n)] at this
      linarith
    have : ξ N * Real.sqrt L = t + t := by ring
    linarith [hn.2]
  have hc := card_le_card hsub
  have hc' := (Nat.cast_le (α := ℝ)).2 (hc.trans (card_union_le _ _))
  push_cast at hc'
  have hE := card_excess_le N t
  have : (#{n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n} : ℝ) / N ≤ 1 / t := by
    rw [div_le_div_iff₀ hN0 ht]; linarith
  have : (#{n ∈ Ioc 0 N | ξ N * Real.sqrt L ≤ |(Ω n : ℝ) - L|} : ℝ) / N ≤
      (#{n ∈ Ioc 0 N | t ≤ |(HardyRamanujan.ω n : ℝ) - L|} : ℝ) / N +
        (#{n ∈ Ioc 0 N | t ≤ (Ω n : ℝ) - HardyRamanujan.ω n} : ℝ) / N := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hc' hN0.le
  linarith

/-- **Almost all `n ≤ N` have `Ω(n) = (1 + o(1)) log log N`**. -/
theorem tendsto_card_far_Ω_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | ε * Real.log (Real.log N) ≤
      |(Ω n : ℝ) - Real.log (Real.log N)|} : ℝ) / N) atTop (𝓝 0) := by
  have hξ : Tendsto (fun N : ℕ => ε * Real.sqrt (Real.log (Real.log N))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_loglog).const_mul_atTop hε
  refine (tendsto_card_far_Ω hξ).congr' ?_
  filter_upwards [tendsto_loglog.eventually_ge_atTop 0] with N hL
  rw [mul_assoc, Real.mul_self_sqrt hL]

end NormalOrder
