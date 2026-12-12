/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Squarefree.Basic

/-!
# Counting irreducible polynomials over a finite field

Let `K` be a finite field with `q` elements and `N_d` the number of monic irreducible polynomials of
degree `d` over `K`. Then:

* `X ^ (q ^ n) - X` is the product of the distinct monic irreducible polynomials whose degree
  divides `n`. It is squarefree, and an irreducible `f` divides it iff `deg f ∣ n`
  (`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`).
* Comparing degrees gives **Gauss's formula** `∑_{d ∣ n} d · N_d = q ^ n`.
* By Möbius inversion, `n · N_n = ∑_{d ∣ n} μ(d) q ^ (n / d)`.

## Main results

* `IrrCount.normalizedFactors_eq`: the factors of `X ^ (q ^ n) - X`.
* `IrrCount.sum_divisors_mul_numIrr`: `∑_{d ∣ n} d · N_d = q ^ n`.
* `IrrCount.mul_numIrr_eq`: the Möbius-inverted formula.
* `IrrCount.numIrr_one`, `IrrCount.prime_mul_numIrr`: `N_1 = q` and `p · N_p = q ^ p - q` for prime
  `p`.
-/

open Polynomial UniqueFactorizationMonoid Finset

namespace IrrCount

variable (K : Type*) [Field K] [Finite K]

/-- The monic irreducible polynomials of degree `d`. -/
def MonicIrr (d : ℕ) : Set K[X] := {f | f.Monic ∧ Irreducible f ∧ f.natDegree = d}

/-- The number `N_d` of monic irreducible polynomials of degree `d`. -/
noncomputable def numIrr (d : ℕ) : ℕ := (MonicIrr K d).ncard

/-- The polynomial `X ^ (q ^ n) - X`. -/
noncomputable def galPoly (n : ℕ) : K[X] := X ^ (Nat.card K) ^ n - X

variable {K}

theorem one_lt_card : 1 < Nat.card K := Finite.one_lt_card

theorem galPoly_monic {n : ℕ} (hn : n ≠ 0) : (galPoly K n).Monic := by
  apply monic_X_pow_sub
  rw [degree_X]
  exact_mod_cast Nat.one_lt_pow hn one_lt_card

theorem galPoly_ne_zero {n : ℕ} (hn : n ≠ 0) : galPoly K n ≠ 0 := (galPoly_monic hn).ne_zero

theorem natDegree_galPoly {n : ℕ} (hn : n ≠ 0) : (galPoly K n).natDegree = Nat.card K ^ n :=
  FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hn one_lt_card

theorem galPoly_squarefree {n : ℕ} (hn : n ≠ 0) : Squarefree (galPoly K n) := by
  have := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  have hdvd : p ∣ Nat.card K ^ n := by
    rw [← CharP.cast_eq_zero_iff K p, Nat.cast_pow, Nat.card_eq_fintype_card,
      FiniteField.cast_card_eq_zero, zero_pow hn]
  exact (galois_poly_separable p _ hdvd).squarefree

section Factors

variable [DecidableEq K]

theorem mem_normalizedFactors {n : ℕ} (hn : n ≠ 0) {f : K[X]} :
    f ∈ normalizedFactors (galPoly K n) ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n := by
  rw [mem_normalizedFactors_iff' (galPoly_ne_zero hn)]
  constructor
  · rintro ⟨hi, hnorm, hdvd⟩
    refine ⟨?_, hi, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.2 hdvd⟩
    rw [← hnorm]
    exact monic_normalize hi.ne_zero
  · rintro ⟨hm, hi, hdeg⟩
    exact ⟨hi, hm.normalize_eq_self, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 hdeg⟩

variable (K) in
/-- The distinct monic irreducible factors of `X ^ (q ^ n) - X`. -/
noncomputable def factors (n : ℕ) : Finset K[X] := (normalizedFactors (galPoly K n)).toFinset

theorem mem_factors {n : ℕ} (hn : n ≠ 0) {f : K[X]} :
    f ∈ factors K n ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n := by
  rw [factors, Multiset.mem_toFinset, mem_normalizedFactors hn]

/-- `X ^ (q ^ n) - X` is the product of the distinct monic irreducibles of degree dividing `n`. -/
theorem prod_factors {n : ℕ} (hn : n ≠ 0) : ∏ f ∈ factors K n, f = galPoly K n := by
  have hnd := (squarefree_iff_nodup_normalizedFactors (galPoly_ne_zero (K := K) hn)).1
    (galPoly_squarefree (K := K) hn)
  rw [factors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup, Multiset.map_id',
    prod_normalizedFactors_eq (galPoly_ne_zero hn), (galPoly_monic hn).normalize_eq_self]

theorem sum_natDegree_factors {n : ℕ} (hn : n ≠ 0) :
    ∑ f ∈ factors K n, f.natDegree = Nat.card K ^ n := by
  rw [← natDegree_galPoly hn, ← prod_factors hn, natDegree_prod_of_monic]
  intro f hf
  exact ((mem_factors hn).1 hf).1

theorem filter_factors {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (((factors K n).filter fun f : K[X] => f.natDegree = d : Finset K[X]) : Set K[X]) =
      MonicIrr K d := by
  ext f
  simp only [coe_filter, mem_factors hn, Set.mem_ofPred_eq, MonicIrr]
  constructor
  · rintro ⟨⟨hm, hi, -⟩, hdeg⟩
    exact ⟨hm, hi, hdeg⟩
  · rintro ⟨hm, hi, hdeg⟩
    exact ⟨⟨hm, hi, hdeg ▸ hd⟩, hdeg⟩

theorem numIrr_eq_card {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    numIrr K d = ((factors K n).filter fun f : K[X] => f.natDegree = d).card := by
  rw [numIrr, ← filter_factors hn hd, Set.ncard_coe_finset]

end Factors

/-- **Gauss's formula**: `∑_{d ∣ n} d · N_d = q ^ n`. -/
theorem sum_divisors_mul_numIrr {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d * numIrr K d = Nat.card K ^ n := by
  classical
  rw [← sum_natDegree_factors hn, ← Finset.sum_fiberwise_of_maps_to
    (g := fun f : K[X] => f.natDegree) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [numIrr_eq_card hn (Nat.dvd_of_mem_divisors hd), Finset.sum_congr rfl
      (fun f hf => (Finset.mem_filter.1 hf).2), Finset.sum_const, smul_eq_mul, mul_comm]
  · intro f hf
    exact Nat.mem_divisors.2 ⟨((mem_factors hn).1 hf).2.2, hn⟩

/-- **Möbius inversion of Gauss's formula**: `n · N_n = ∑_{d ∣ n} μ(d) q ^ (n / d)`. -/
theorem mul_numIrr_eq {n : ℕ} (hn : n ≠ 0) :
    (n * numIrr K n : ℤ) = ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℤ) * (Nat.card K : ℤ) ^ x.2 := by
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => (d * numIrr K d : ℤ)) (g := fun n => (Nat.card K : ℤ) ^ n)).1
    (fun n hn => by exact_mod_cast sum_divisors_mul_numIrr (K := K) hn.ne') n
    (Nat.pos_of_ne_zero hn)
  exact this.symm

/-- There are `q` monic irreducible polynomials of degree one. -/
theorem numIrr_one : numIrr K 1 = Nat.card K := by
  simpa using sum_divisors_mul_numIrr (K := K) one_ne_zero

/-- For a prime `p`, `p · N_p = q ^ p - q`. -/
theorem prime_mul_numIrr {p : ℕ} (hp : p.Prime) : p * numIrr K p + Nat.card K = Nat.card K ^ p := by
  have h := sum_divisors_mul_numIrr (K := K) hp.ne_zero
  rw [hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one), one_mul, numIrr_one] at h
  omega

/-- Over a field with `q` elements, there are `(q ^ 2 - q) / 2` monic irreducible quadratics:
`2 N_2 + q = q ^ 2`. -/
theorem two_mul_numIrr_two : 2 * numIrr K 2 + Nat.card K = Nat.card K ^ 2 :=
  prime_mul_numIrr Nat.prime_two

/-- The degree-`d` term of Gauss's formula is at most `q ^ d`. -/
theorem mul_numIrr_le {d : ℕ} (hd : d ≠ 0) : d * numIrr K d ≤ Nat.card K ^ d := by
  rw [← sum_divisors_mul_numIrr hd]
  exact Finset.single_le_sum (f := fun d => d * numIrr K d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self d hd)

end IrrCount
