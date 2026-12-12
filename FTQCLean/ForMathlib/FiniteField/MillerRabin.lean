/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

/-!
# Randomised primality tests: Fermat and Miller–Rabin

* `fermatLiars n`: the bases `a ∈ (ℤ/n)ˣ` with `a^{n-1} = 1`. They form a subgroup (the
  kernel of `a ↦ a^{n-1}`).
* `two_mul_card_le`: if one Fermat witness exists, at most half of the units are liars
  (Lagrange), so each independent round of the test errs with probability at most `1/2`.
* `fermatLiars_prime`: for primes every unit is a liar (Fermat's little theorem).
* `strong_prime` (**soundness of Miller–Rabin**): if `p` is prime, `p - 1 = 2^s d` and
  `a ≢ 0`, then `a^d = 1` or `a^{2^r d} = -1` for some `r < s`. The last term of
  `a^d, a^{2d}, …, a^{2^s d} = 1` that differs from `1` squares to `1`, and in a field it must
  be `-1`.
* `not_prime_of_witness`: a strong witness certifies compositeness.

(Carmichael numbers, for which no Fermat witness exists, are in
`Mathlib.NumberTheory.CarmichaelNumber`.)

## References

* G. L. Miller, *Riemann's hypothesis and tests for primality*, J. Comput. System Sci. 13
  (1976).
* M. O. Rabin, *Probabilistic algorithm for testing primality*, J. Number Theory 12 (1980).
-/

open Finset

namespace MillerRabin

variable {n : ℕ}

/-- The **Fermat liars** `{a ∈ (ℤ/n)ˣ : a^{n-1} = 1}`, a subgroup. -/
def fermatLiars (n : ℕ) : Subgroup (ZMod n)ˣ := (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker

theorem mem_fermatLiars {a : (ZMod n)ˣ} : a ∈ fermatLiars n ↔ a ^ (n - 1) = 1 := by
  simp [fermatLiars]

/-- **If some unit is a Fermat witness, at most half of the units are liars** (Lagrange), so
`k` independent rounds of the Fermat test err with probability at most `2^{-k}`. -/
theorem two_mul_card_le [NeZero n] (h : fermatLiars n ≠ ⊤) :
    2 * Nat.card (fermatLiars n) ≤ Nat.card (ZMod n)ˣ := by
  rw [← (fermatLiars n).index_mul_card]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : (fermatLiars n).index ≠ 1 := fun h1 => h (Subgroup.index_eq_one.1 h1)
  have h0 : (fermatLiars n).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  omega

/-- **Soundness of the Fermat test**: for a prime `p` every unit is a liar. -/
theorem fermatLiars_prime {p : ℕ} [Fact p.Prime] : fermatLiars p = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.2 fun a => mem_fermatLiars.2 ?_
  ext
  push_cast
  exact ZMod.pow_card_sub_one_eq_one a.ne_zero

/-- **Soundness of the Miller–Rabin test**: if `p` is prime and `p - 1 = 2^s d`, every
`a ≠ 0 (mod p)` satisfies `a^d = 1` or `a^{2^r d} = -1` for some `r < s`. -/
theorem strong_prime {p : ℕ} [hp : Fact p.Prime] {s d : ℕ} (hsd : p - 1 = 2 ^ s * d)
    {a : ZMod p} (ha : a ≠ 0) : a ^ d = 1 ∨ ∃ r < s, a ^ (2 ^ r * d) = -1 := by
  have hfin : a ^ (2 ^ s * d) = 1 := by rw [← hsd]; exact ZMod.pow_card_sub_one_eq_one ha
  have hex : ∃ r, a ^ (2 ^ r * d) = 1 := ⟨s, hfin⟩
  classical
  have hrs : Nat.find hex ≤ s := Nat.find_min' hex hfin
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · left
    have := Nat.find_spec hex
    rw [h0] at this
    simpa using this
  · right
    obtain ⟨q, hq⟩ : ∃ q, Nat.find hex = q + 1 := ⟨Nat.find hex - 1, by omega⟩
    refine ⟨q, by omega, ?_⟩
    have hq1 : a ^ (2 ^ q * d) ≠ 1 := Nat.find_min hex (by omega)
    have hr1 : a ^ (2 ^ (q + 1) * d) = 1 := hq ▸ Nat.find_spec hex
    have hsq : a ^ (2 ^ q * d) * a ^ (2 ^ q * d) = 1 := by
      rw [← pow_add, show 2 ^ q * d + 2 ^ q * d = 2 ^ (q + 1) * d by ring]; exact hr1
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exact absurd h hq1
    · exact h

/-- **A Miller–Rabin witness certifies compositeness**: if `p - 1 = 2^s d`, `a ≠ 0`,
`a^d ≠ 1` and `a^{2^r d} ≠ -1` for all `r < s`, then `p` is not prime. -/
theorem not_prime_of_witness {p s d : ℕ} (hsd : p - 1 = 2 ^ s * d) {a : ℕ}
    (ha : (a : ZMod p) ≠ 0) (h1 : (a : ZMod p) ^ d ≠ 1)
    (h2 : ∀ r < s, (a : ZMod p) ^ (2 ^ r * d) ≠ -1) : ¬ p.Prime := by
  intro hp
  have := Fact.mk hp
  rcases strong_prime hsd ha with h | ⟨r, hr, h⟩
  · exact h1 h
  · exact h2 r hr h

end MillerRabin
