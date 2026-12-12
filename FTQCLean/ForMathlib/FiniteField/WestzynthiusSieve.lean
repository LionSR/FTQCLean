/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WestzynthiusCover
import FTQCLean.ForMathlib.FiniteField.RankinSmooth

/-!
# The sieve step of Westzynthius' theorem

To cover `[1, KN]` by one residue class modulo each prime `p ≤ 2N`:

* primes `z < p ≤ N` take the class `0`; the survivors `T` are `z`-smooth or have a prime factor
  in `(N, KN]`, so `#T ≤ Ψ(KN, z) + K π(KN)` (`Westzynthius.card_T_le`);
* primes `p ≤ z` are chosen greedily (`Westzynthius.exists_greedy`), leaving at most
  `#T ∏_{p ≤ z} (1 - 1/p)` survivors;
* if these are at most `π(2N) - π(N)`, each gets its own prime in `(N, 2N]`
  (`Westzynthius.exists_cover`).
-/

open Finset

namespace Westzynthius

lemma Icc_one_eq (X : ℕ) : Icc 1 X = Ioc 0 X := by ext n; simp only [mem_Icc, mem_Ioc]; omega

/-- Survivors of sieving `[1, KN]` by `0 mod p` for the primes `z < p ≤ N`. -/
def T (K N z : ℕ) : Finset ℕ :=
  {n ∈ Icc 1 (K * N) | ∀ p ∈ {p ∈ Nat.primesLE N | z < p}, n % p ≠ 0}

lemma card_T_le (K N z : ℕ) :
    (#(T K N z) : ℝ) ≤ RankinSmooth.Psi (K * N) z + K * Nat.primeCounting (K * N) := by
  set S₄ := {q ∈ Nat.primesLE (K * N) | N < q}
  have hsub : T K N z ⊆ {n ∈ Icc 1 (K * N) | ∀ p ∈ n.primeFactors, p ≤ z} ∪
      S₄.biUnion fun q => {n ∈ Icc 1 (K * N) | q ∣ n} := by
    intro n hn
    rw [T, mem_filter] at hn
    rw [mem_union, mem_filter, mem_biUnion]
    by_cases hs : ∀ p ∈ n.primeFactors, p ≤ z
    · exact Or.inl ⟨hn.1, hs⟩
    · right
      push Not at hs
      obtain ⟨q, hq, hzq⟩ := hs
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqn := Nat.dvd_of_mem_primeFactors hq
      have hn1 := mem_Icc.1 hn.1
      have hqle : q ≤ K * N := (Nat.le_of_dvd (by omega) hqn).trans hn1.2
      have hNq : N < q := by
        by_contra hc
        push Not at hc
        exact hn.2 q (mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hc, hqp⟩, hzq⟩)
          (Nat.mod_eq_zero_of_dvd hqn)
      exact ⟨q, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hqle, hqp⟩, hNq⟩, mem_filter.2 ⟨hn.1, hqn⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le {n ∈ Icc 1 (K * N) | ∀ p ∈ n.primeFactors, p ≤ z}
    (S₄.biUnion fun q => {n ∈ Icc 1 (K * N) | q ∣ n})
  have h3 : #(S₄.biUnion fun q => {n ∈ Icc 1 (K * N) | q ∣ n}) ≤ K * Nat.primeCounting (K * N) := by
    refine card_biUnion_le.trans ?_
    calc ∑ q ∈ S₄, #{n ∈ Icc 1 (K * N) | q ∣ n} ≤ ∑ _q ∈ S₄, K := by
          refine sum_le_sum fun q hq => ?_
          rw [mem_filter] at hq
          rw [Icc_one_eq, Nat.Ioc_filter_dvd_card_eq_div]
          exact Nat.div_le_of_le_mul (by rw [mul_comm q]; exact Nat.mul_le_mul_left K hq.2.le)
      _ = #S₄ * K := by rw [sum_const, smul_eq_mul]
      _ ≤ Nat.primeCounting (K * N) * K := by
          refine Nat.mul_le_mul_right K ?_
          rw [← Nat.primesLE_card_eq_primeCounting]
          exact card_le_card (filter_subset _ _)
      _ = K * Nat.primeCounting (K * N) := mul_comm _ _
  have : #(T K N z) ≤ RankinSmooth.Psi (K * N) z + K * Nat.primeCounting (K * N) := by
    unfold RankinSmooth.Psi; omega
  exact_mod_cast this

lemma card_big_primes (N : ℕ) :
    #{p ∈ Nat.primesLE (2 * N) | N < p} = Nat.primeCounting (2 * N) - Nat.primeCounting N := by
  have e : {p ∈ Nat.primesLE (2 * N) | N < p} = Nat.primesLE (2 * N) \ Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, by by_contra h; exact h3 ⟨by omega, h2⟩⟩
  rw [e, card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- **The covering**: if the survivors of the sieve, thinned by the greedy choice for the primes
`≤ z`, are fewer than the primes in `(N, 2N]`, then `[1, KN]` is covered by one residue class
modulo each prime `≤ 2N`. -/
theorem exists_cover (K N z : ℕ) (hz : z ≤ N)
    (hbound : ((RankinSmooth.Psi (K * N) z : ℝ) + K * Nat.primeCounting (K * N)) *
      ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) ≤
        (Nat.primeCounting (2 * N) : ℝ) - Nat.primeCounting N) :
    ∃ a : ℕ → ℕ, ∀ n ∈ Icc 1 (K * N), ∃ p ∈ Nat.primesLE (2 * N), n % p = a p % p := by
  classical
  obtain ⟨a₁, ha₁⟩ := exists_greedy (Nat.primesLE z)
    (fun p hp => (Nat.mem_primesLE.1 hp).2.pos) (T K N z)
  set T₁ := {t ∈ T K N z | ∀ p ∈ Nat.primesLE z, t % p ≠ a₁ p}
  set S₃ := {p ∈ Nat.primesLE (2 * N) | N < p}
  have hprod0 : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) := by
    refine prod_nonneg fun p hp => ?_
    have h2 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact h2
  have hcard : #T₁ ≤ #S₃ := by
    have h := ha₁.trans ((mul_le_mul_of_nonneg_right (card_T_le K N z) hprod0).trans hbound)
    have hle : Nat.primeCounting N ≤ Nat.primeCounting (2 * N) :=
      Nat.monotone_primeCounting (by omega)
    rw [card_big_primes]
    have : (#T₁ : ℝ) ≤ ((Nat.primeCounting (2 * N) - Nat.primeCounting N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; exact h
    exact_mod_cast this
  obtain ⟨a₃, ha₃⟩ := exists_one_each S₃ T₁ hcard
  refine ⟨fun p => if p ≤ z then a₁ p else if p ≤ N then 0 else a₃ p, fun n hn => ?_⟩
  by_cases hnT : n ∈ T K N z
  · by_cases hnT₁ : n ∈ T₁
    · obtain ⟨p, hp, e⟩ := ha₃ n hnT₁
      rw [mem_filter] at hp
      refine ⟨p, hp.1, ?_⟩
      simp only [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬p ≤ z)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬p ≤ N))]
      rw [← e, Nat.mod_mod]
    · have : ∃ p ∈ Nat.primesLE z, n % p = a₁ p := by
        by_contra hc
        push Not at hc
        exact hnT₁ (mem_filter.2 ⟨hnT, hc⟩)
      obtain ⟨p, hp, e⟩ := this
      have hpz := (Nat.mem_primesLE.1 hp).1
      refine ⟨p, Nat.mem_primesLE.2 ⟨by omega, (Nat.mem_primesLE.1 hp).2⟩, ?_⟩
      simp only [ite_eq_left_of_eq_true _ _ (eq_true hpz)]
      rw [← e, Nat.mod_mod]
  · have : ∃ p ∈ {p ∈ Nat.primesLE N | z < p}, n % p = 0 := by
      by_contra hc
      push Not at hc
      exact hnT (mem_filter.2 ⟨hn, hc⟩)
    obtain ⟨p, hp, e⟩ := this
    rw [mem_filter] at hp
    have hpN := (Nat.mem_primesLE.1 hp.1).1
    refine ⟨p, Nat.mem_primesLE.2 ⟨by omega, (Nat.mem_primesLE.1 hp.1).2⟩, ?_⟩
    simp only [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬p ≤ z)),
      ite_eq_left_of_eq_true _ _ (eq_true hpN), Nat.zero_mod]
    exact e

end Westzynthius
