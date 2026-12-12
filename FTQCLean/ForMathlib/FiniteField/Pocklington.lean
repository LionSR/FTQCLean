/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Pocklington's primality test and Proth's theorem

* `prime_pow_dvd_sub_one`: if `p ∣ N` is prime, `a ^ (N - 1) = 1` and `a ^ ((N - 1) / q) - 1`
  is a unit mod `N`, then every power `q ^ e ∣ N - 1` divides `p - 1`.
* `dvd_sub_one`: under Pocklington's hypotheses for every prime `q ∣ F` (with `F ∣ N - 1`),
  every prime factor `p` of `N` satisfies `F ∣ p - 1`.
* `pocklington`: **Pocklington's test.**  If moreover `N < (F + 1) ^ 2`, then `N` is prime.
* `proth`: **Proth's theorem.**  If `N = k * 2 ^ n + 1` with `k < 2 ^ n` and
  `a ^ ((N - 1) / 2) = -1` in `ZMod N`, then `N` is prime.
-/

namespace Pocklington

/-- A power of `q` dividing `N - 1` divides `p - 1` for each prime factor `p` of `N`. -/
theorem prime_pow_dvd_sub_one {N p q e : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hq : q.Prime)
    (he : 0 < e) (hqe : q ^ e ∣ N - 1) (a : ZMod N) (ha : a ^ (N - 1) = 1)
    (hu : IsUnit (a ^ ((N - 1) / q) - 1)) : q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  obtain ⟨m, hm⟩ := hqe
  set b : ZMod p := φ a ^ m
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hfin : b ^ q ^ (n + 1) = 1 := by
    simp only [b, ← pow_mul, mul_comm m, ← hm, ← map_pow, ha, map_one]
  have hqpos : 0 < q := hq.pos
  have hdiv : (N - 1) / q = q ^ n * m := by
    rw [hm, pow_succ]
    rw [show q ^ n * q * m = q * (q ^ n * m) by ring, Nat.mul_div_cancel_left _ hqpos]
  have hnot : ¬ b ^ q ^ n = 1 := by
    intro h
    have hu' := hu.map φ
    rw [map_sub, map_pow, map_one, hdiv, mul_comm, pow_mul] at hu'
    simp only [b] at h
    rw [h, sub_self] at hu'
    exact not_isUnit_zero hu'
  have : Fact q.Prime := ⟨hq⟩
  have hord := orderOf_eq_prime_pow hnot hfin
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hfin; exact zero_ne_one hfin
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hb0

/-- Under Pocklington's hypotheses, `F ∣ p - 1` for every prime factor `p` of `N`. -/
theorem dvd_sub_one {N F p : ℕ} (hF : F ∣ N - 1) (hF0 : F ≠ 0) (hp : p.Prime) (hpN : p ∣ N)
    (h : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod N, a ^ (N - 1) = 1 ∧
      IsUnit (a ^ ((N - 1) / q) - 1)) : F ∣ p - 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  rw [← Nat.factorization_le_iff_dvd hF0 hp1]
  intro q
  by_cases hq : q.Prime
  · by_cases he : F.factorization q = 0
    · rw [he]; exact Nat.zero_le _
    · have hqF : q ∣ F := Nat.dvd_of_factorization_pos he
      obtain ⟨a, ha, hu⟩ := h q hq hqF
      have hqe : q ^ F.factorization q ∣ N - 1 := (Nat.ordProj_dvd F q).trans hF
      have := prime_pow_dvd_sub_one hp hpN hq (Nat.pos_of_ne_zero he) hqe a ha hu
      exact (hq.pow_dvd_iff_le_factorization hp1).1 this
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- **Pocklington's primality test.** -/
theorem pocklington {N F : ℕ} (hN : 2 ≤ N) (hF : F ∣ N - 1) (hFN : N < (F + 1) ^ 2)
    (h : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod N, a ^ (N - 1) = 1 ∧
      IsUnit (a ^ ((N - 1) / q) - 1)) : N.Prime := by
  by_contra hNp
  have hF0 : F ≠ 0 := by
    rintro rfl; rw [zero_dvd_iff] at hF; omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd := dvd_sub_one hF hF0 hp (Nat.minFac_dvd N) h
  have hp1 : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd; omega
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
  omega

/-- **Proth's theorem.** -/
theorem proth {N k n : ℕ} (hNdef : N = k * 2 ^ n + 1) (hn : 0 < n) (hk : k < 2 ^ n)
    (hk0 : 0 < k) (a : ZMod N) (ha : a ^ ((N - 1) / 2) = -1) : N.Prime := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN : 2 ≤ N := by nlinarith
  have hN1 : N - 1 = k * 2 ^ n := by omega
  have heven : N - 1 = 2 * ((N - 1) / 2) := by
    rw [hN1]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm, pow_succ]
    rw [show k * (2 ^ m * 2) = 2 * (k * 2 ^ m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  apply pocklington (F := 2 ^ n) hN ⟨k, by rw [hN1, mul_comm]⟩
  · have : N < 2 ^ n * 2 ^ n + 1 := by
      have := Nat.mul_lt_mul_of_pos_right hk (show 0 < 2 ^ n by positivity); omega
    nlinarith
  · intro q hq hqF
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
      (hq.dvd_of_dvd_pow hqF)
    subst hq2
    refine ⟨a, ?_, ?_⟩
    · rw [heven, pow_mul', ha, neg_one_sq]
    · rw [ha]
      have hodd : Nat.Coprime 2 N := by
        rw [Nat.coprime_two_left]
        refine ⟨k * 2 ^ (n - 1), ?_⟩
        obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hNdef, hm, pow_succ, Nat.add_sub_cancel]; ring
      have hu : IsUnit ((2 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hodd
      have e : (-1 : ZMod N) - 1 = -((2 : ℕ) : ZMod N) := by push_cast; ring
      rw [e]; exact hu.neg

end Pocklington
