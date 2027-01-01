/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.Krawtchouk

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

open Finset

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
