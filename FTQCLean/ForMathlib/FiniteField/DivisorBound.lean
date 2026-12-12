/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The divisor bound `d(n) = O(n^ε)`

For every `ε > 0`,

`d(n) ≤ max(1, 1/(ε log 2))^{⌊2^{1/ε}⌋ + 1} · n^ε`   (`DivisorBound.card_divisors_le_rpow`),

and hence `d(n) ≤ n^ε` for all large `n` (`DivisorBound.eventually_card_divisors_le`).

## Proof

`d(n)/n^ε = ∏_{p^a ∥ n} (a + 1)/p^{aε}`. A prime with `p^ε ≥ 2` contributes
`(a + 1)/2^a ≤ 1` (`factor_le_one`); any prime contributes at most `max(1, 1/(ε log 2))`, since
`p^{aε} ≥ e^{aε log 2} ≥ 1 + aε log 2` (`factor_le`). The primes with `p^ε < 2` satisfy
`p ≤ 2^{1/ε}`, so there are at most `⌊2^{1/ε}⌋ + 1` of them.
-/

open Finset Real

namespace DivisorBound

lemma card_divisors_eq_prod {n : ℕ} (hn : n ≠ 0) :
    #n.divisors = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

lemma rpow_eq_prod {n : ℕ} (hn : n ≠ 0) (ε : ℝ) :
    (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
  have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  rw [h1, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  refine prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

/-- The local factor `(a + 1) / p^{aε}` is at most `max 1 (1/(ε log 2))`. -/
lemma factor_le {p a : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    (a + 1 : ℝ) ≤ max 1 (1 / (ε * log 2)) * ((p : ℝ) ^ ε) ^ a := by
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set c := ε * log 2
  have hc : 0 < c := by positivity
  have h1 : 1 + a * c ≤ ((p : ℝ) ^ ε) ^ a := by
    calc 1 + a * c ≤ exp (a * c) := by have := add_one_le_exp (a * c); linarith
      _ = ((2 : ℝ) ^ ε) ^ a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            Real.rpow_def_of_pos (by norm_num)]
          congr 1; simp only [c]; ring
      _ ≤ ((p : ℝ) ^ ε) ^ a := by
          gcongr
          exact_mod_cast hp
  have hK1 : 1 ≤ max 1 (1 / c) := le_max_left _ _
  have hK2 : 1 / c ≤ max 1 (1 / c) := le_max_right _ _
  have ha : (0 : ℝ) ≤ a := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rcases le_or_gt 1 c with h | h
  · have e1 := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ 1 + a * c)
    have e2 := mul_le_mul_of_nonneg_left h ha
    linarith
  · have : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
    have e : 1 / c * (1 + a * c) = 1 / c + a := by field_simp
    nlinarith

/-- When `p^ε ≥ 2` the local factor is at most `1`. -/
lemma factor_le_one {p a : ℕ} {ε : ℝ} (h : 2 ≤ (p : ℝ) ^ ε) :
    (a + 1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ a := by
  calc (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr

/-- **The divisor bound** `d(n) ≤ C(ε) n^ε`, with
`C(ε) = max 1 (1/(ε log 2)) ^ (⌊2^{1/ε}⌋ + 1)`. -/
theorem card_divisors_le_rpow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (#n.divisors : ℝ) ≤
      max 1 (1 / (ε * log 2)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * (n : ℝ) ^ ε := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  set K := max 1 (1 / (ε * log 2))
  set T := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hK : 1 ≤ K := le_max_left _ _
  set s := n.primeFactors
  set small := s.filter (fun p : ℕ => (p : ℝ) ^ ε < 2)
  have hsmall : #small ≤ T := by
    have : small ⊆ range T := by
      intro p hp
      simp only [small, mem_filter] at hp
      rw [mem_range, Nat.lt_succ_iff]
      refine Nat.le_floor ?_
      have h0 : (0 : ℝ) ≤ p := by positivity
      calc (p : ℝ) = ((p : ℝ) ^ ε) ^ (1 / ε) := by
            rw [← Real.rpow_mul h0, mul_one_div_cancel hε.ne', Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (1 / ε) :=
            Real.rpow_le_rpow (by positivity) hp.2.le (by positivity)
    exact (card_le_card this).trans (by simp)
  have hprod : (#n.divisors : ℝ) ≤
      (∏ p ∈ s, if (p : ℝ) ^ ε < 2 then K else 1) * (n : ℝ) ^ ε := by
    rw [card_divisors_eq_prod hn.ne', rpow_eq_prod hn.ne', ← prod_mul_distrib]
    push_cast
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact factor_le hp2 hε
    · rw [one_mul]; exact factor_le_one (not_lt.mp h)
  refine hprod.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  exact pow_le_pow_right₀ hK hsmall

/-- `d(n) = O(n^ε)` for every `ε > 0`. -/
theorem exists_card_divisors_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ n : ℕ, (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε :=
  ⟨_, fun n => card_divisors_le_rpow n hε⟩


/-- Eventually `d(n) ≤ n^ε`, for every `ε > 0`. -/
theorem eventually_card_divisors_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (#n.divisors : ℝ) ≤ (n : ℝ) ^ ε := by
  set C := max 1 (1 / (ε / 2 * log 2)) ^ (⌊(2 : ℝ) ^ (1 / (ε / 2))⌋₊ + 1)
  have hC : 1 ≤ C := one_le_pow₀ (le_max_left _ _)
  refine ⟨⌈C ^ (2 / ε)⌉₊, fun n hn => ?_⟩
  have hn' : C ^ (2 / ε) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hCn : C ≤ (n : ℝ) ^ (ε / 2) := by
    calc C = (C ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by linarith)]; field_simp; rw [Real.rpow_one]
      _ ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hn' (by positivity)
  calc (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ (ε / 2) := card_divisors_le_rpow n (by positivity)
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
    _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add' (by positivity) (by positivity)]; ring_nf

end DivisorBound
