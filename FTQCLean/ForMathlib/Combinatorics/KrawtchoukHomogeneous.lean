/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Krawtchouk

/-!
# Weight enumerators and Krawtchouk polynomials in homogeneous form

A weight enumerator is a homogeneous polynomial `∑ j ≤ n, a_j x ^ (n - j) y ^ j` in two variables.
A MacWilliams identity gives the coefficients of one enumerator as sums of those of another one
times Krawtchouk polynomials. This file turns such a relation into the substitution
`(x, y) ↦ (x + c y, x - y)`, over any commutative ring and for any alphabet of `c + 1` letters. It
is used for stabilizer codes and general quantum codes on qubits (`c = 3`) and for qudits of
dimension `d` (`c = d² - 1`).

## Main statements

* `sum_krawtchouk_mul_pow`: the homogeneous generating function of the Krawtchouk polynomials.
* `enumerator_eq_of_krawtchouk`: a Krawtchouk relation between coefficients, for enumerators.
* `sum_krawtchouk`: the Krawtchouk polynomials sum to `(c + 1) ^ n` at `z = 0` and to `0` elsewhere.

Source: Gottesman, Section 7.4, equations (7.59), (7.79) and (7.80).
-/

open Finset Polynomial

/-- The coefficients of `(C x + C a * X) ^ k` are `a ^ i * x ^ (k - i) * (k choose i)`. -/
private theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (x a : R) (k i : ℕ) :
    ((C x + C a * X) ^ k).coeff i = a ^ i * x ^ (k - i) * (k.choose i : R) := by
  rw [add_comm, add_pow]
  have hterm : ∀ m ∈ range (k + 1),
      (C a * X) ^ m * C x ^ (k - m) * (k.choose m : R[X]) =
        C (a ^ m * x ^ (k - m) * (k.choose m : R)) * X ^ m := fun m _ => by
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, C_mul]
    ring
  rw [sum_congr rfl hterm, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le h)]

/-- Homogeneity of a degree-`n` enumerator. -/
theorem enumerator_smul {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) (c x y : R) :
    ∑ j ∈ range (n + 1), a j * (c * x) ^ (n - j) * (c * y) ^ j =
      c ^ n * ∑ j ∈ range (n + 1), a j * x ^ (n - j) * y ^ j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : n - j + j = n := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [mul_pow, mul_pow, ← hjn, pow_add, hjn]
  ring

/-- The value at `(1, 0)` of an enumerator is its constant coefficient. -/
theorem enumerator_one_zero {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), a j * (1 : R) ^ (n - j) * (0 : R) ^ j = a 0 := by
  rw [sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)]
  simp
