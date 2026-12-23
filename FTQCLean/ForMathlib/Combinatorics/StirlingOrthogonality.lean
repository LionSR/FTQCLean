/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.StirlingFirstPoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The orthogonality relations of the Stirling numbers

Write `S(n, k)` for the Stirling numbers of the second kind and `c(n, k)` for the unsigned
Stirling numbers of the first kind.

## Main results

* `StirlingOrthogonality.coeff_descPochhammer`: the falling factorial is
  `x (x - 1) ⋯ (x - n + 1) = ∑ₖ (-1)^{n+k} c(n, k) xᵏ`.
* `StirlingOrthogonality.X_pow_eq_sum`: `xⁿ = ∑ⱼ S(n, j) x (x - 1) ⋯ (x - j + 1)` as integer
  polynomials (they agree at every natural number).
* `StirlingOrthogonality.sum_stirlingSecond_mul_stirlingFirst`:
  `∑ⱼ (-1)^{j+k} S(n, j) c(j, k) = [n = k]`.
* `StirlingOrthogonality.sum_stirlingFirst_mul_stirlingSecond`:
  `∑ⱼ (-1)^{n+j} c(n, j) S(j, k) = [n = k]`, since a one-sided inverse of a square matrix is
  two-sided.

## References

* D. E. Knuth, *The Art of Computer Programming, Vol. 1*, §1.2.6, eq. (33).
-/

open Polynomial Finset

namespace StirlingOrthogonality

/-- The coefficients of the falling factorial are signed Stirling numbers of the first kind. -/
theorem coeff_descPochhammer (n k : ℕ) :
    (descPochhammer ℤ n).coeff k = (-1) ^ (n + k) * (Nat.stirlingFirst n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, ← C_eq_natCast, coeff_mul_C]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero, ih, Nat.stirlingFirst_succ_zero]
      cases n with
      | zero => simp
      | succ n => simp [Nat.stirlingFirst_succ_zero]
    | succ k =>
      rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

/-- **`xⁿ = ∑ⱼ S(n, j) x^{\underline{j}}`** as integer polynomials. -/
theorem X_pow_eq_sum (n : ℕ) :
    (X ^ n : ℤ[X]) = ∑ j ∈ range (n + 1), C (Nat.stirlingSecond n j : ℤ) * descPochhammer ℤ j := by
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m n

/-- **First orthogonality relation.** `∑ⱼ (-1)^{j+k} S(n, j) c(j, k) = [n = k]`. -/
theorem sum_stirlingSecond_mul_stirlingFirst (n k : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.stirlingSecond n j : ℤ) * ((-1) ^ (j + k) * Nat.stirlingFirst j k) =
      if n = k then 1 else 0 := by
  have h := congrArg (fun p => AddMonoidAlgebra.coeff p k) (X_pow_eq_sum n)
  beta_reduce at h
  rw [coeff_X_pow, finsetSum_coeff] at h
  simp only [coeff_C_mul, coeff_descPochhammer] at h
  rw [← h]
  split_ifs <;> omega

/-- The matrices `S` and `c'(j, k) = (-1)^{j+k} c(j, k)` on `{0, …, N}`. -/
def matS (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ := fun n j => Nat.stirlingSecond n j

/-- The signed Stirling matrix of the first kind. -/
def matC (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  fun j k => (-1) ^ ((j : ℕ) + k) * Nat.stirlingFirst j k

theorem matS_mul_matC (N : ℕ) : matS N * matC N = 1 := by
  ext n k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := sum_stirlingSecond_mul_stirlingFirst n k
  simp_rw [Fin.ext_iff]
  rw [← h]
  simp only [matS, matC]
  rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.stirlingSecond n j : ℤ) *
    ((-1) ^ (j + k) * Nat.stirlingFirst j k)) (N + 1)]
  refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
  rw [Nat.stirlingSecond_eq_zero_of_lt (by simp at hj; omega)]
  simp

/-- **Second orthogonality relation.** `∑ⱼ (-1)^{n+j} c(n, j) S(j, k) = [n = k]`. -/
theorem sum_stirlingFirst_mul_stirlingSecond (n k : ℕ) :
    ∑ j ∈ range (n + 1), ((-1) ^ (n + j) * (Nat.stirlingFirst n j : ℤ)) * Nat.stirlingSecond j k =
      if n = k then 1 else 0 := by
  have hBA : matC (n + k) * matS (n + k) = 1 := mul_eq_one_comm.1 (matS_mul_matC (n + k))
  have h := congrFun (congrFun hBA ⟨n, by omega⟩) ⟨k, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [matS, matC, Fin.mk.injEq] at h
  rw [← h, Fin.sum_univ_eq_sum_range (fun j => ((-1) ^ (n + j) * (Nat.stirlingFirst n j : ℤ)) *
    Nat.stirlingSecond j k) (n + k + 1)]
  refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [Nat.stirlingFirst_eq_zero_of_lt (by simp at hj; omega)]
  simp

end StirlingOrthogonality
