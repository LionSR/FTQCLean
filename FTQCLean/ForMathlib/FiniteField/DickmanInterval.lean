/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensInterval
import FTQCLean.ForMathlib.FiniteField.PrimeNumberTheorem

/-!
# The Dickman function on `[1, 2]`

For `1/2 ≤ a ≤ 1`, the proportion of `n ≤ N` that have a prime factor `p > N^a` tends to
`log (1/a)`. Equivalently, the proportion of `N^a`-smooth `n ≤ N` tends to `ρ(u) = 1 - log u`
for `u = 1/a ∈ [1, 2]`, where `ρ` is the Dickman function.

## Proof

Since `a ≥ 1/2`, two distinct primes `> N^a` have product `> N`, so each `n ≤ N` has at most
one such prime factor and `#{n ≤ N : ∃ p > N^a, p ∣ n} = ∑_{N^a < p ≤ N} ⌊N/p⌋`. This is
`N ∑_{N^a < p ≤ N} 1/p + O(π(N))`. Mertens' theorem on intervals
(`Mertens.tendsto_P_sub_P_rpow`) gives `∑_{N^a < p ≤ N} 1/p → log (1/a)`, and `π(N) = o(N)`.

## Main results

* `Dickman.card_bigSet`: `#bigSet N M = ∑_{M < p ≤ N} ⌊N/p⌋` when `(M+1)² > N`.
* `Dickman.tendsto_card_bigSet_div`: the proportion with a prime factor `> N^a` tends to
  `log (1/a)`.
* `Dickman.tendsto_card_smooth_div`: the proportion of `N^a`-smooth numbers tends to
  `1 - log (1/a)`.
-/

open Finset Real Filter Topology

namespace Dickman

lemma mem_primesLE {p n : ℕ} : p ∈ Nat.primesLE n ↔ p ≤ n ∧ p.Prime := by
  rw [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]

/-- The primes in `(M, N]`. -/
def bigPrimes (N M : ℕ) : Finset ℕ := {p ∈ Nat.primesLE N | M < p}

/-- The integers `n ≤ N` with a prime factor `p > M`. -/
def bigSet (N M : ℕ) : Finset ℕ := (bigPrimes N M).biUnion fun p => {n ∈ Ioc 0 N | p ∣ n}

lemma mem_bigSet {N M n : ℕ} :
    n ∈ bigSet N M ↔ n ∈ Ioc 0 N ∧ ∃ p, p.Prime ∧ p ∣ n ∧ M < p := by
  simp only [bigSet, bigPrimes, mem_filter, mem_biUnion, mem_Ioc, mem_primesLE]
  constructor
  · rintro ⟨p, ⟨⟨-, hp⟩, hMp⟩, ⟨hn0, hnN⟩, hpn⟩
    exact ⟨⟨hn0, hnN⟩, p, hp, hpn, hMp⟩
  · rintro ⟨⟨hn0, hnN⟩, p, hp, hpn, hMp⟩
    exact ⟨p, ⟨⟨(Nat.le_of_dvd hn0 hpn).trans hnN, hp⟩, hMp⟩, ⟨hn0, hnN⟩, hpn⟩

/-- If `(M+1)² > N`, the multiples of distinct primes `> M` up to `N` are disjoint. -/
lemma card_bigSet {N M : ℕ} (hNM : N < (M + 1) * (M + 1)) :
    #(bigSet N M) = ∑ p ∈ bigPrimes N M, N / p := by
  rw [bigSet, card_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    have hp0 : 0 < p := by
      simp only [bigPrimes, mem_filter, mem_primesLE] at hp
      exact hp.1.2.pos
    rw [Nat.Ioc_filter_dvd_card_eq_div]
  · intro p hp q hq hpq
    simp only [bigPrimes, coe_filter, Set.mem_ofPred_eq, mem_primesLE] at hp hq
    rw [Function.onFun, disjoint_left]
    intro n hn hn'
    simp only [mem_filter, mem_Ioc] at hn hn'
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1.2 hq.1.2).2 hpq
    have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hn.2 hn'.2
    have hle : p * q ≤ N := (Nat.le_of_dvd hn.1.1 hpq_dvd).trans hn.1.2
    have : (M + 1) * (M + 1) ≤ p * q := Nat.mul_le_mul hp.2 hq.2
    omega

lemma P_sub_P_eq (N M : ℕ) (hMN : M ≤ N) :
    Mertens.P N - Mertens.P M = ∑ p ∈ bigPrimes N M, 1 / (p : ℝ) := by
  have h := sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => M < p) (fun p => 1 / (p : ℝ))
  have e : {p ∈ Nat.primesLE N | ¬ M < p} = Nat.primesLE M := by
    ext p
    simp only [mem_filter, mem_primesLE, not_lt]
    constructor
    · rintro ⟨⟨-, hp⟩, hpM⟩; exact ⟨hpM, hp⟩
    · rintro ⟨hpM, hp⟩; exact ⟨⟨hpM.trans hMN, hp⟩, hpM⟩
  rw [e] at h
  rw [Mertens.P, Mertens.P, ← h, bigPrimes]
  ring

lemma card_bigPrimes_le (N M : ℕ) : #(bigPrimes N M) ≤ Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact card_filter_le _ _

/-- `π(N)/N → 0`. -/
lemma tendsto_primeCounting_div :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) / N) atTop (𝓝 0) := by
  have h := ElementaryPNT.tendsto_primeCounting_mul_log_div.mul
    (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  simp only [Function.comp]
  field_simp

lemma card_bigSet_bounds {N M : ℕ} (hNM : N < (M + 1) * (M + 1)) (hMN : M ≤ N) :
    (N : ℝ) * (Mertens.P N - Mertens.P M) - Nat.primeCounting N ≤ #(bigSet N M) ∧
      (#(bigSet N M) : ℝ) ≤ N * (Mertens.P N - Mertens.P M) := by
  rw [card_bigSet hNM, P_sub_P_eq N M hMN, mul_sum]
  push_cast
  have hc : (#(bigPrimes N M) : ℝ) ≤ Nat.primeCounting N := by
    exact_mod_cast card_bigPrimes_le N M
  have hp0 : ∀ p ∈ bigPrimes N M, (0 : ℝ) < p := fun p hp => by
    simp only [bigPrimes, mem_filter, mem_primesLE] at hp
    exact_mod_cast hp.1.2.pos
  constructor
  · have : ∑ p ∈ bigPrimes N M, ((N : ℝ) * (1 / (p : ℝ)) - 1) ≤
        ∑ p ∈ bigPrimes N M, ((N / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := hp0 p hp
      have h := Nat.lt_div_mul_add (a := N) (b := p) (by exact_mod_cast hp')
      have : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
      have e : (N : ℝ) * (1 / (p : ℝ)) = N / p := by ring
      rw [e, div_sub_one hp'.ne', div_le_iff₀ hp']
      linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  · refine sum_le_sum fun p hp => ?_
    have e : (N : ℝ) * (1 / (p : ℝ)) = N / p := by ring
    rw [e]
    exact Nat.cast_div_le

/-- **The Dickman function on `[1, 2]`**: for `1/2 ≤ a ≤ 1`, the proportion of `n ≤ N` with a
prime factor `p > N^a` tends to `log (1/a)`. -/
theorem tendsto_card_bigSet_div {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun N : ℕ => (#(bigSet N ⌊(N : ℝ) ^ a⌋₊) : ℝ) / N) atTop
      (𝓝 (Real.log (1 / a))) := by
  have ha0 : 0 < a := by linarith
  have hP := Mertens.tendsto_P_sub_P_rpow ha0 ha1
  have hlow := hP.sub tendsto_primeCounting_div
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hP ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hMN : ⌊(N : ℝ) ^ a⌋₊ ≤ N := by
      refine Nat.floor_le_of_le ?_
      calc (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 ha1
        _ = N := Real.rpow_one _
    have hNM : N < (⌊(N : ℝ) ^ a⌋₊ + 1) * (⌊(N : ℝ) ^ a⌋₊ + 1) := by
      have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ a)
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ a * (N : ℝ) ^ a := by
        rw [← Real.rpow_add hN0]
        calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (N : ℝ) ^ (a + a) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h3 : (N : ℝ) < ((⌊(N : ℝ) ^ a⌋₊ : ℝ) + 1) * ((⌊(N : ℝ) ^ a⌋₊ : ℝ) + 1) := by
        have : 0 ≤ (N : ℝ) ^ a := Real.rpow_nonneg hN0.le _
        nlinarith
      exact_mod_cast h3
    obtain ⟨hlo, hhi⟩ := card_bigSet_bounds hNM hMN
  · rw [le_div_iff₀ hN0]
    have e : (Mertens.P N - Mertens.P ⌊(N : ℝ) ^ a⌋₊ - (Nat.primeCounting N : ℝ) / N) * N =
        N * (Mertens.P N - Mertens.P ⌊(N : ℝ) ^ a⌋₊) - Nat.primeCounting N := by
      field_simp
    linarith
  · rw [div_le_iff₀ hN0]
    linarith

/-- Equivalently, the proportion of `n ≤ N` all of whose prime factors are `≤ N^a` tends to
`ρ(1/a) = 1 - log (1/a)`. -/
theorem tendsto_card_smooth_div {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun N : ℕ => (#(Ioc 0 N \ bigSet N ⌊(N : ℝ) ^ a⌋₊) : ℝ) / N) atTop
      (𝓝 (1 - Real.log (1 / a))) := by
  have h := (tendsto_card_bigSet_div ha ha1).const_sub 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub : bigSet N ⌊(N : ℝ) ^ a⌋₊ ⊆ Ioc 0 N := fun n hn => (mem_bigSet.1 hn).1
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), Nat.card_Ioc, Nat.sub_zero]
  field_simp

end Dickman
