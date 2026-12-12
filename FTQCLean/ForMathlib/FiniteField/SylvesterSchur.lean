/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Sylvester–Schur theorem for `n > k²`

The Sylvester–Schur theorem says that for `n ≥ 2k`, `C(n, k)` has a prime factor greater than
`k`. We prove the range `n > k²`, `k ≥ 9`, which follows from a short counting argument.

## Proof

If every prime factor of `C = C(n, k)` were at most `k`, then since `p^{v_p(C)} ≤ n`
(`Nat.pow_factorization_choose_le`), `C ≤ n^{π(k)}`. For `k ≥ 9`, `2π(k) ≤ k`: odd primes
`p ≤ k` inject into `[1, k/2] \ {4}` by `p ↦ ⌊p/2⌋`. So `C² ≤ nᵏ`. On the other hand
`nᵏ ≤ kᵏ C`, since `(n - i)/(k - i) ≥ n/k`. Together `n^{2k} ≤ k^{2k} nᵏ`, i.e. `n ≤ k²`.

## Main results

* `SylvesterSchur.pow_le_pow_mul_choose`: `nᵏ ≤ kᵏ C(n, k)` for `k ≤ n`.
* `SylvesterSchur.two_mul_card_primesLE_le`: `2 π(k) ≤ k` for `k ≥ 9`.
* `SylvesterSchur.exists_prime_gt_dvd_choose`: `C(n, k)` has a prime factor `> k`.
* `SylvesterSchur.exists_sub_prime_gt_dvd`: some `n - i`, `i < k`, has a prime factor `> k`.

## References

* J. J. Sylvester, *On arithmetical series*, Messenger of Math. 21 (1892).
* P. Erdős, *A theorem of Sylvester and Schur*, J. London Math. Soc. 9 (1934).
-/

open Finset Nat

namespace SylvesterSchur

/-- `nᵏ ≤ kᵏ C(n, k)` for `k ≤ n`. -/
theorem pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) : n ^ k ≤ k ^ k * n.choose k := by
  have h : ∏ i ∈ range k, (n * (k - i)) ≤ ∏ i ∈ range k, (k * (n - i)) := by
    refine prod_le_prod fun i _ => ?_
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm n k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkn) _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range,
    ← descFactorial_eq_prod_range, ← descFactorial_eq_prod_range, descFactorial_self,
    descFactorial_eq_factorial_mul_choose] at h
  have hf := factorial_pos k
  have : n ^ k * k ! ≤ (k ^ k * n.choose k) * k ! := by
    calc n ^ k * k ! ≤ k ^ k * (k ! * n.choose k) := h
      _ = (k ^ k * n.choose k) * k ! := by ring
  exact Nat.le_of_mul_le_mul_right this hf

/-- `2 π(k) ≤ k` for `k ≥ 9`: odd primes `p ≤ k` inject into `[1, k/2] \ {4}` via `p ↦ p/2`. -/
theorem two_mul_card_primesLE_le {k : ℕ} (hk : 9 ≤ k) : 2 * #(primesLE k) ≤ k := by
  have hinj : Set.InjOn (· / 2) ↑((primesLE k).erase 2) := by
    intro p hp q hq hpq
    simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_primesLE, Set.mem_singleton_iff] at hp hq
    have hp2 := hp.1.2.eq_one_or_self_of_dvd 2
    have hq2 := hq.1.2.eq_one_or_self_of_dvd 2
    have hpo : p % 2 = 1 := by
      rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd (hp2 ⟨r, by omega⟩) (by omega)
      · omega
    have hqo : q % 2 = 1 := by
      rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd (hq2 ⟨r, by omega⟩) (by omega)
      · omega
    simp only at hpq
    omega
  have hmaps : Set.MapsTo (· / 2) ↑((primesLE k).erase 2) ↑((Icc 1 (k / 2)).erase 4) := by
    intro p hp
    simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_primesLE, Set.mem_singleton_iff] at hp
    obtain ⟨⟨hpk, hpp⟩, hp2⟩ := hp
    have h2 := hpp.two_le
    simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨by omega, by omega⟩, fun h4 => ?_⟩
    have h89 : p = 8 ∨ p = 9 := by omega
    rcases h89 with rfl | rfl
    · exact absurd hpp (by decide)
    · exact absurd hpp (by decide)
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_erase_of_mem (mem_primesLE.2 ⟨by omega, prime_two⟩),
    card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), card_Icc] at hc
  have := (primesLE k).card_pos.2 ⟨2, mem_primesLE.2 ⟨by omega, prime_two⟩⟩
  omega

/-- If every prime factor of `C(n, k)` is at most `k`, then `C(n, k) ≤ n^π(k)`. -/
theorem choose_le_pow_of_forall {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (h : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : n.choose k ≤ n ^ #(primesLE k) := by
  have hC : n.choose k ≠ 0 := (choose_pos hkn).ne'
  have hsub : (n.choose k).primeFactors ⊆ primesLE k := fun p hp => by
    rw [mem_primeFactors] at hp
    exact mem_primesLE.2 ⟨h p hp.1 hp.2.1, hp.1⟩
  calc n.choose k = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p := by
        exact Nat.prod_primeFactors_pow_factorization hC
    _ ≤ ∏ _p ∈ (n.choose k).primeFactors, n :=
        prod_le_prod fun p _ => pow_factorization_choose_le hn
    _ = n ^ #(n.choose k).primeFactors := prod_const _
    _ ≤ n ^ #(primesLE k) := Nat.pow_le_pow_right hn (card_le_card hsub)

/-- **Sylvester–Schur for `n > k²`**: if `k ≥ 9` and `n > k²`, then `C(n, k)` has a prime factor
greater than `k`. Equivalently, among `n - k + 1, …, n` some number has a prime factor `> k`. -/
theorem exists_prime_gt_dvd_choose {n k : ℕ} (hk : 9 ≤ k) (hn : k ^ 2 < n) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  by_contra hne
  push Not at hne
  have hkn : k ≤ n := by nlinarith
  have hC := choose_le_pow_of_forall (by omega) hkn fun p hp hpd => by
    by_contra hlt
    exact hne p hp (by omega) hpd
  have hπ := two_mul_card_primesLE_le hk
  have hn0 : 0 < n := by omega
  have h1 := pow_le_pow_mul_choose hkn
  -- `n^(2k) ≤ k^(2k) C² ≤ k^(2k) n^k`
  have h2 : (n.choose k) ^ 2 ≤ n ^ k := by
    calc (n.choose k) ^ 2 ≤ (n ^ #(primesLE k)) ^ 2 := Nat.pow_le_pow_left hC 2
      _ = n ^ (2 * #(primesLE k)) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ k := Nat.pow_le_pow_right hn0 hπ
  have h3 : n ^ k * n ^ k ≤ (k ^ 2) ^ k * n ^ k := by
    calc n ^ k * n ^ k = (n ^ k) ^ 2 := by ring
      _ ≤ (k ^ k * n.choose k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (k ^ 2) ^ k * (n.choose k) ^ 2 := by ring
      _ ≤ (k ^ 2) ^ k * n ^ k := Nat.mul_le_mul_left _ h2
  have h4 : n ^ k ≤ (k ^ 2) ^ k := Nat.le_of_mul_le_mul_right h3 (pow_pos hn0 _)
  have h5 : n ≤ k ^ 2 := (Nat.pow_le_pow_iff_left (by omega)).1 h4
  omega

/-- **Sylvester's theorem for `n > k²`**: if `k ≥ 9` and `n > k²`, one of the `k` consecutive
numbers `n, n - 1, …, n - k + 1` has a prime factor greater than `k`. -/
theorem exists_sub_prime_gt_dvd {n k : ℕ} (hk : 9 ≤ k) (hn : k ^ 2 < n) :
    ∃ i < k, ∃ p, p.Prime ∧ k < p ∧ p ∣ n - i := by
  obtain ⟨p, hp, hkp, hpd⟩ := exists_prime_gt_dvd_choose hk hn
  have : p ∣ ∏ i ∈ range k, (n - i) := by
    rw [← descFactorial_eq_prod_range, descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hpd _
  obtain ⟨i, hi, hpi⟩ := (_root_.Prime.dvd_finsetProd_iff hp.prime _).1 this
  exact ⟨i, mem_range.1 hi, p, hp, hkp, hpi⟩

end SylvesterSchur
