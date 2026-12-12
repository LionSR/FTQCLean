/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.NormalOrder

/-!
# The normal order of the divisor function

Since `2^ω(n) ≤ d(n) ≤ 2^Ω(n)`, the normal orders of `ω` and `Ω` give: for every `ε > 0`, all but
`o(N)` integers `n ≤ N` satisfy `|log₂ d(n) - log log N| < ε log log N`, i.e.
`d(n) = (log N)^{log 2 + o(1)}` for almost all `n ≤ N`.

* `DivisorNormalOrder.two_pow_ω_le`, `DivisorNormalOrder.card_divisors_le`;
* `DivisorNormalOrder.tendsto_card_far_D`.
-/

open Finset Real Filter Topology
open scoped ArithmeticFunction.Omega

namespace DivisorNormalOrder

lemma two_pow_ω_le {n : ℕ} (hn : n ≠ 0) : 2 ^ HardyRamanujan.ω n ≤ #n.divisors := by
  rw [Nat.card_divisors hn, HardyRamanujan.ω]
  refine Finset.pow_card_le_prod _ _ _ fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  omega

lemma card_divisors_le {n : ℕ} (hn : n ≠ 0) : #n.divisors ≤ 2 ^ Ω n := by
  rw [Nat.card_divisors hn, OmegaExcess.cardFactors_eq_sum, ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p _ => Nat.lt_two_pow_self

/-- `log₂ d(n)`. -/
noncomputable def D (n : ℕ) : ℝ := Real.log (#n.divisors) / Real.log 2

lemma ω_le_D {n : ℕ} (hn : n ≠ 0) : (HardyRamanujan.ω n : ℝ) ≤ D n := by
  rw [D, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast two_pow_ω_le hn)

lemma D_le_Ω {n : ℕ} (hn : n ≠ 0) : D n ≤ Ω n := by
  have h0 : (0 : ℝ) < #n.divisors := by
    exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 hn)
  rw [D, div_le_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
  exact Real.log_le_log h0 (by exact_mod_cast card_divisors_le hn)

theorem tendsto_card_far_ω_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | ε * Real.log (Real.log N) ≤
      |(HardyRamanujan.ω n : ℝ) - Real.log (Real.log N)|} : ℝ) / N) atTop (𝓝 0) := by
  have hξ : Tendsto (fun N : ℕ => ε * Real.sqrt (Real.log (Real.log N))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp NormalOrder.tendsto_loglog).const_mul_atTop hε
  refine (NormalOrder.tendsto_card_far_ω hξ).congr' ?_
  filter_upwards [NormalOrder.tendsto_loglog.eventually_ge_atTop 0] with N hL
  rw [mul_assoc, Real.mul_self_sqrt hL]

/-- **Normal order of the divisor function**: for every `ε > 0`, all but `o(N)` integers
`n ≤ N` satisfy `|log₂ d(n) - log log N| < ε log log N`. -/
theorem tendsto_card_far_D {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | ε * Real.log (Real.log N) ≤
      |D n - Real.log (Real.log N)|} : ℝ) / N) atTop (𝓝 0) := by
  have h := (tendsto_card_far_ω_mul hε).add (NormalOrder.tendsto_card_far_Ω_mul hε)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  set L := Real.log (Real.log N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {n ∈ Ioc 0 N | ε * L ≤ |D n - L|} ⊆
      {n ∈ Ioc 0 N | ε * L ≤ |(HardyRamanujan.ω n : ℝ) - L|} ∪
        {n ∈ Ioc 0 N | ε * L ≤ |(Ω n : ℝ) - L|} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    push Not at hc
    have h1 := abs_lt.1 (hc.1 hn.1)
    have h2 := abs_lt.1 (hc.2 hn.1)
    have hn0 : n ≠ 0 := (mem_Ioc.1 hn.1).1.ne'
    have h3 := ω_le_D hn0
    have h4 := D_le_Ω hn0
    have := hn.2
    rw [le_abs] at this
    rcases this with h | h <;> linarith
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc hN0.le

end DivisorNormalOrder
