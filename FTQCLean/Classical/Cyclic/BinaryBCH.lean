/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.BCHBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import FTQCLean.Binary.F2

/-!
# Cyclic Reed–Solomon, binary BCH and Hamming codes

**Reed–Solomon codes.** When `α ∈ K` itself, the minimal polynomials have degree `1` and the BCH
code of designed distance `δ` has dimension at least `n - δ + 1` and minimum weight at least `δ`
(`CyclicCode.reedSolomon_params`): it meets the Singleton bound.

**Conjugates.** Over a finite field `K` with `q` elements, `p(x^q) = p(x)^q` for `p ∈ K[X]`
(`CyclicCode.aeval_pow_card`), so `x` and `x^q` have the same minimal polynomial
(`CyclicCode.minpoly_pow_card`).

**Binary BCH codes.** Over `𝔽₂`, `α^{2^a e}` and `α^e` are conjugate, so the narrow-sense
generator for designed distance `2t + 1` only needs the minimal polynomials of the odd powers
`α, α^3, …, α^{2t - 1}`: its degree is at most `t [L : 𝔽₂]` (`CyclicCode.natDegree_bchGen_two_le`),
so the code has dimension at least `n - t [L : 𝔽₂]` and minimum weight at least `2t + 1`
(`CyclicCode.binaryBCH_params`). For `t = 1` and `α` a primitive element of `𝔽_{2^m}` these are
the cyclic Hamming codes of length `2^m - 1`, dimension at least `2^m - 1 - m` and minimum weight
at least `3` (`CyclicCode.hamming_params`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 7, §6,
  Ch. 9, §2, Ch. 10.
-/

open Polynomial Finset Module

namespace CyclicCode

section ReedSolomon

variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

/-- **Cyclic Reed–Solomon codes are MDS.** For a primitive `n`-th root of unity `α ∈ K`, the BCH
code of designed distance `δ` has dimension at least `n - (δ - 1)` and minimum weight at least
`δ`. -/
theorem reedSolomon_params [DecidableEq K] {α : K} (hα : IsPrimitiveRoot α n) (b δ : ℕ) :
    n - (δ - 1) ≤ finrank K (gen n (bchGen K α b δ)) ∧
      ∀ c ∈ gen n (bchGen K α b δ), c ≠ 0 → δ ≤ hammingNorm c := by
  have h := bch_params (K := K) (L := K) hα b δ
  rwa [finrank_self, mul_one] at h

end ReedSolomon

section Conjugates

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

/-- Over a finite field with `q` elements, `p(x^q) = p(x)^q`. -/
theorem aeval_pow_card (x : L) (p : K[X]) :
    aeval (x ^ Fintype.card K) p = aeval x p ^ Fintype.card K := by
  have h := Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom K L) x p
  simpa [FiniteField.coe_frobeniusAlgHom] using h

/-- Over a finite field with `q` elements, `x` and `x^q` have the same minimal polynomial. -/
theorem minpoly_pow_card [FiniteDimensional K L] (x : L) :
    minpoly K (x ^ Fintype.card K) = minpoly K x := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) ?_ (minpoly.monic hx)).symm
  rw [aeval_pow_card, minpoly.aeval, zero_pow Fintype.card_ne_zero]

end Conjugates

section Binary

variable {L : Type*} [Field L] [Algebra F2 L] [FiniteDimensional F2 L] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Over `𝔽₂`, `α^{2^a e}` and `α^e` have the same minimal polynomial. -/
theorem minpoly_two_pow_mul (α : L) (a e : ℕ) :
    minpoly F2 (α ^ (2 ^ a * e)) = minpoly F2 (α ^ e) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := minpoly_pow_card (K := F2) (α ^ (2 ^ a * e))
    rw [ZMod.card, ← pow_mul] at h
    rw [← ih, ← h]
    congr 2
    ring

omit [NeZero n] in
/-- Over `𝔽₂`, the narrow-sense BCH generator of designed distance `2t + 1` has degree at most
`t [L : 𝔽₂]`. -/
theorem natDegree_bchGen_two_le (α : L) (t : ℕ) :
    (bchGen F2 α 1 (2 * t + 1)).natDegree ≤ t * finrank F2 L := by
  classical
  set G : F2[X] := (range t).lcm fun i => minpoly F2 (α ^ (2 * i + 1))
  have hdvd : bchGen F2 α 1 (2 * t + 1) ∣ G := by
    refine bchGen_dvd_of fun j hj => ?_
    obtain ⟨a, e, he, hje⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero j)
    obtain ⟨i, rfl⟩ := he
    rw [Nat.succ_eq_add_one] at hje
    rw [add_comm 1 j, hje, minpoly_two_pow_mul]
    refine Finset.dvd_lcm (Finset.mem_range.2 ?_)
    have : 2 * i + 1 ≤ j + 1 := by
      rw [hje]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)
    omega
  have hG0 : G ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨i, -, hi⟩
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F2) (α ^ (2 * i + 1))) hi
  refine (natDegree_le_of_dvd hdvd hG0).trans ((natDegree_lcm_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (finrank F2 L) fun i _ =>
    minpoly.natDegree_le (A := F2) (α ^ (2 * i + 1))).trans ?_
  simp

/-- **Binary BCH codes.** For a primitive `n`-th root of unity `α` in an extension `L` of `𝔽₂`,
the narrow-sense BCH code of designed distance `2t + 1` has dimension at least `n - t [L : 𝔽₂]`
and every nonzero codeword has weight at least `2t + 1`. -/
theorem binaryBCH_params {α : L} (hα : IsPrimitiveRoot α n) (t : ℕ) :
    n - t * finrank F2 L ≤ finrank F2 (gen n (bchGen F2 α 1 (2 * t + 1))) ∧
      ∀ c ∈ gen n (bchGen F2 α 1 (2 * t + 1)), c ≠ 0 → 2 * t + 1 ≤ hammingNorm c := by
  refine ⟨?_, (bch_params hα 1 (2 * t + 1)).2⟩
  rw [finrank_gen (bchGen_monic α 1 _) (bchGen_dvd hα 1 _)]
  exact Nat.sub_le_sub_left (natDegree_bchGen_two_le α t) n

/-- **Cyclic Hamming codes.** For a primitive `n`-th root of unity `α` in an extension `L` of
`𝔽₂` of degree `m`, the cyclic code generated by the minimal polynomial of `α` has dimension at
least `n - m` and minimum weight at least `3`. -/
theorem hamming_params {α : L} (hα : IsPrimitiveRoot α n) :
    n - finrank F2 L ≤ finrank F2 (gen n (bchGen F2 α 1 3)) ∧
      ∀ c ∈ gen n (bchGen F2 α 1 3), c ≠ 0 → 3 ≤ hammingNorm c := by
  have h := binaryBCH_params hα 1
  rwa [one_mul] at h

end Binary

end CyclicCode
