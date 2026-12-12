/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Multiplicative Hilbert 90 for finite fields

Let `L / K` be an extension of finite fields with `|K| = q`. An element `a ∈ L` has norm
`N_{L/K}(a) = 1` if and only if `a = y ^ (q - 1) = y ^ q / y` for some `y ≠ 0`.

**Proof.** `N(a) = a ^ d` with `d = (|L| - 1) / (q - 1)`, and `Lˣ` is cyclic of order
`d (q - 1)`. In a cyclic group of order `m k`, the solutions of `x ^ m = 1` are exactly the
`k`-th powers (`MultiplicativeHilbert90.pow_eq_one_iff_exists_pow`): writing `x = gⁱ` for a
generator `g`, `x ^ m = 1` iff `m k ∣ i m` iff `k ∣ i`.

## Main results

* `MultiplicativeHilbert90.pow_eq_one_iff_exists_pow`: the group-theoretic statement.
* `MultiplicativeHilbert90.norm_eq_one_iff` (**Hilbert 90**): `N(a) = 1 ↔ ∃ y ≠ 0, y ^ (q - 1) = a`.

## References

* R. Lidl, H. Niederreiter, *Finite Fields*, Cambridge University Press (1997), Theorem 2.28
  (and Exercise 2.33 for the norm-one form).
-/

namespace MultiplicativeHilbert90

/-- In a cyclic group of order `m k`, `x ^ m = 1` iff `x` is a `k`-th power. -/
theorem pow_eq_one_iff_exists_pow {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {m k : ℕ}
    (hG : Nat.card G = m * k) (hm : 0 < m) (x : G) :
    x ^ m = 1 ↔ ∃ y : G, y ^ k = x := by
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (hg x)
    have hord : orderOf g = m * k := (orderOf_eq_card_of_forall_mem_powers hg).trans hG
    rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.symm, hord, mul_comm i] at hx
    obtain ⟨j, hj⟩ := (Nat.mul_dvd_mul_iff_left hm).1 hx
    exact ⟨g ^ j, by rw [← pow_mul, mul_comm, hj, mul_comm]⟩
  · rintro ⟨y, rfl⟩
    rw [← pow_mul, mul_comm, ← hG, pow_card_eq_one']

variable {K L : Type*} [Field K] [Field L] [Fintype K] [Finite L] [Algebra K L]

/-- `q - 1 ∣ |L| - 1`. -/
lemma card_sub_one_dvd : Fintype.card K - 1 ∣ Nat.card L - 1 := by
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := L)]
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card K) 1 (Module.finrank K L)

/-- **Hilbert 90.** `N_{L/K}(a) = 1` iff `a = y ^ (q - 1)` for some `y ≠ 0`. -/
theorem norm_eq_one_iff (a : L) :
    Algebra.norm K a = 1 ↔ ∃ y : L, y ≠ 0 ∧ y ^ (Fintype.card K - 1) = a := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hL : 1 < Nat.card L := Finite.one_lt_card
  set d := (Nat.card L - 1) / (Fintype.card K - 1)
  have hd : Nat.card L - 1 = d * (Fintype.card K - 1) := (Nat.div_mul_cancel card_sub_one_dvd).symm
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hd; omega
    · exact h
  have hnorm : ∀ x : L, Algebra.norm K x = 1 ↔ x ^ d = 1 := fun x => by
    rw [← (algebraMap K L).injective.eq_iff, FiniteField.algebraMap_norm_eq_pow,
      Nat.card_eq_fintype_card (α := K), map_one]
  rw [hnorm]
  constructor
  · intro ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hd0.ne'] at ha
      exact zero_ne_one ha
    have hG : Nat.card Lˣ = d * (Fintype.card K - 1) := by rw [Nat.card_units, hd]
    obtain ⟨y, hy⟩ := (pow_eq_one_iff_exists_pow hG hd0 (Units.mk0 a ha0)).1
      (Units.ext (by simpa using ha))
    exact ⟨y, y.ne_zero, by simpa using congrArg Units.val hy⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← pow_mul, mul_comm, ← hd]
    have := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one y hy

end MultiplicativeHilbert90
