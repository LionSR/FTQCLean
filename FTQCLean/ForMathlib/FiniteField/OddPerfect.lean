/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Euler's theorem on odd perfect numbers

**Theorem** (`euler`). If `n` is an odd perfect number, then exactly one prime `p` divides `n` to
an odd power `α`, and `p ≡ α ≡ 1 (mod 4)`; that is, `n = p^α m²` with `p ∤ m`.

Proof: `σ(n) = 2n ≡ 2 (mod 4)` and `σ(n) = ∏_{q^b ∥ n} σ(q^b)`, so exactly one factor is even and
it is `≡ 2 (mod 4)`. For an odd prime `q`, `σ(q^b) = 1 + q + ⋯ + q^b ≡ b + 1 (mod 2)`; moreover
`σ(q^b) ≡ b + 1 (mod 4)` if `q ≡ 1 (mod 4)` and `σ(q^b) ≡ 0 (mod 4)` if `q ≡ 3 (mod 4)` and `b`
is odd.

## References
* L. Euler, *De numeris amicabilibus*, Opuscula varii argumenti 2 (1750).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddPerfect

/-- The geometric sum `1 + q + ⋯ + q^b`. -/
def G (q b : ℕ) : ℕ := ∑ j ∈ range (b + 1), q ^ j

theorem G_succ (q b : ℕ) : G q (b + 1) = G q b + q ^ (b + 1) := by
  rw [G, sum_range_succ, ← G]

theorem G_mod_two {q : ℕ} (hq : q % 2 = 1) (b : ℕ) : G q b % 2 = (b + 1) % 2 := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    rw [G_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

theorem G_mod_four_of_one {q : ℕ} (hq : q % 4 = 1) (b : ℕ) : G q b % 4 = (b + 1) % 4 := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    rw [G_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

theorem pow_mod_four_of_three {q : ℕ} (hq : q % 4 = 3) (j : ℕ) :
    q ^ j % 4 = if j % 2 = 0 then 1 else 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]
    split_ifs <;> omega

theorem G_mod_four_of_three {q : ℕ} (hq : q % 4 = 3) (b : ℕ) :
    G q b % 4 = if b % 2 = 0 then 1 else 0 := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    rw [G_succ, Nat.add_mod, ih, pow_mod_four_of_three hq]
    split_ifs <;> omega

theorem sigma_prime_pow {q : ℕ} (hq : q.Prime) (b : ℕ) : σ 1 (q ^ b) = G q b := by
  rw [sigma_apply_prime_pow hq, G]
  simp

theorem G_pos (q b : ℕ) : 0 < G q b := by
  rw [G, sum_range_succ']
  simp

/-- **Euler**: an odd perfect number is `p^α m²` with `p ≡ α ≡ 1 (mod 4)`. -/
theorem euler {n : ℕ} (hodd : Odd n) (hperf : n.Perfect) :
    ∃ p, p.Prime ∧ p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q, q ≠ p → Even (n.factorization q) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2n : ¬2 ∣ n := by
    rintro ⟨k, rfl⟩
    exact Nat.not_even_iff_odd.mpr hodd ⟨k, by ring⟩
  have hσ2 : (σ 1 n).factorization 2 = 1 := by
    rw [hσ, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2n]
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, G q (n.factorization q) := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn0,
      Finsupp.prod, Nat.support_factorization]
    exact prod_congr rfl fun q hq => sigma_prime_pow (Nat.prime_of_mem_primeFactors hq) _
  set v : ℕ → ℕ := fun q => (G q (n.factorization q)).factorization 2 with hv
  have hsum : ∑ q ∈ n.primeFactors, v q = 1 := by
    rw [← hσ2, hprod, Nat.factorization_prod fun q _ => (G_pos _ _).ne']
    simp [v]
  obtain ⟨p, hp, hvp⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hsplit := add_sum_erase _ v hp
  rw [hsum] at hsplit
  have hvp1 : v p = 1 := by omega
  have hrest : ∀ q ∈ n.primeFactors.erase p, v q = 0 :=
    sum_eq_zero_iff.mp (by omega)
  have hodd_prime : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    by_contra h
    exact h2n (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hqd)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  -- the special prime
  set α := n.factorization p
  have hvp1' : (G p α).factorization 2 = 1 := hvp1
  have hG2 : 2 ∣ G p α := Nat.dvd_of_factorization_pos (by rw [hvp1']; exact one_ne_zero)
  have hG4 : ¬4 ∣ G p α := by
    intro h4
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (G_pos p α).ne').mp
      (by norm_num; exact h4 : 2 ^ 2 ∣ G p α)
    omega
  have hGmod : G p α % 4 = 2 := by omega
  have hp4 : p % 4 = 1 := by
    have h := hodd_prime p hp
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h1 | h3
    · exact h1
    · have := G_mod_four_of_three h3 α
      split_ifs at this <;> omega
  refine ⟨p, hpp, hp4, ?_, fun q hqp => ?_⟩
  · have := G_mod_four_of_one hp4 α
    omega
  · by_cases hq : q ∈ n.primeFactors
    · have hvq := hrest q (mem_erase.mpr ⟨hqp, hq⟩)
      simp only [v] at hvq
      have hGodd : G q (n.factorization q) % 2 = 1 := by
        rw [Nat.factorization_eq_zero_iff] at hvq
        rcases hvq with h | h | h
        · exact absurd Nat.prime_two h
        · omega
        · exact absurd h (G_pos _ _).ne'
      have := G_mod_two (hodd_prime q hq) (n.factorization q)
      rw [Nat.even_iff]
      omega
    · have h0 : n.factorization q = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [h0]
      exact ⟨0, rfl⟩

end OddPerfect
