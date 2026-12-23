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

/-- The homogeneous generating identity of the Krawtchouk polynomials over any commutative ring:
`∑ j ≤ n, K_j(z) * x ^ (n - j) * y ^ j = (x + c * y) ^ (n - z) * (x - y) ^ z` for `z ≤ n`
(Gottesman, eq. (7.80), homogenized, for an alphabet of `c + 1` letters). -/
theorem sum_krawtchouk_mul_pow {R : Type*} [CommRing R] (c n z : ℕ) (hz : z ≤ n) (x y : R) :
    ∑ j ∈ range (n + 1), (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j =
      (x + (c : R) * y) ^ (n - z) * (x - y) ^ z := by
  let Q : R[X] := (C x + C ((c : R) * y) * X) ^ (n - z) * (C x + C (-y) * X) ^ z
  have hcoeff : ∀ j, Q.coeff j = (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j := by
    intro j
    rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      krawtchouk]
    push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    simp only [Prod.swap, coeff_C_add_C_mul_X_pow]
    by_cases h1 : m ≤ z
    · by_cases h2 : j - m ≤ n - z
      · have hxpow : x ^ (n - z - (j - m)) * x ^ (z - m) = x ^ (n - j) := by
          rw [← pow_add]
          congr 1
          omega
        have hypow : y ^ (j - m) * y ^ m = y ^ j := by
          rw [← pow_add]
          congr 1
          omega
        calc ((c : R) * y) ^ (j - m) * x ^ (n - z - (j - m)) * ((n - z).choose (j - m) : R) *
              ((-y) ^ m * x ^ (z - m) * (z.choose m : R))
            = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) *
                ((n - z).choose (j - m) : R) *
                (x ^ (n - z - (j - m)) * x ^ (z - m)) * (y ^ (j - m) * y ^ m) := by
              rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
              ring
          _ = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) *
                ((n - z).choose (j - m) : R) * x ^ (n - j) * y ^ j := by
              rw [hxpow, hypow]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h2)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1)]
  have hdeg : Q.natDegree < n + 1 := by
    have h1 : ((C x + C ((c : R) * y) * X) ^ (n - z)).natDegree ≤ n - z := by compute_degree
    have h2 : ((C x + C (-y) * X) ^ z).natDegree ≤ z := by compute_degree
    have h3 : Q.natDegree ≤ (n - z) + z := natDegree_mul_le.trans (add_le_add h1 h2)
    omega
  have hQ : ∑ j ∈ range (n + 1), C (Q.coeff j) * X ^ j = Q :=
    (as_sum_range_C_mul_X_pow' Q hdeg).symm
  simp_rw [hcoeff] at hQ
  have heval := congrArg (evalRingHom (1 : R)) hQ
  simpa only [Q, map_sum, map_mul, map_pow, map_add, coe_evalRingHom, eval_C, eval_X, one_pow,
    mul_one, ← sub_eq_add_neg] using heval

/-- Turning a Krawtchouk relation `s * b j = ∑ i ≤ n, a i * K_j(i)` into the homogeneous
bivariate identity `s * ∑ b_j x^(n-j) y^j = ∑ a_i (x + c y)^(n-i) (x - y)^i`. -/
theorem enumerator_eq_of_krawtchouk {R : Type*} [CommRing R] {c n : ℕ} (s : R)
    (a b : ℕ → R)
    (h : ∀ j, s * b j = ∑ i ∈ range (n + 1), a i * (krawtchouk c n j i : R)) (x y : R) :
    s * ∑ j ∈ range (n + 1), b j * x ^ (n - j) * y ^ j =
      ∑ i ∈ range (n + 1), a i * (x + (c : R) * y) ^ (n - i) * (x - y) ^ i := by
  rw [mul_sum]
  calc ∑ j ∈ range (n + 1), s * (b j * x ^ (n - j) * y ^ j)
      = ∑ j ∈ range (n + 1), (s * b j) * x ^ (n - j) * y ^ j :=
        sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          a i * ((krawtchouk c n j i : R) * x ^ (n - j) * y ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h j, sum_mul, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i ∈ range (n + 1), a i *
          ∑ j ∈ range (n + 1), (krawtchouk c n j i : R) * x ^ (n - j) * y ^ j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = ∑ i ∈ range (n + 1), a i * (x + (c : R) * y) ^ (n - i) * (x - y) ^ i := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_krawtchouk_mul_pow c n i (Nat.lt_succ_iff.1 (mem_range.1 hi)) x y, mul_assoc]

/-- The Krawtchouk polynomials for `c + 1` letters sum to `(c + 1)ⁿ [z = 0]`. -/
theorem sum_krawtchouk (c n z : ℕ) (hz : z ≤ n) :
    ∑ j ∈ range (n + 1), krawtchouk c n j z = if z = 0 then ((c : ℤ) + 1) ^ n else 0 := by
  have h := sum_krawtchouk_mul_pow (R := ℤ) c n z hz 1 1
  simp only [Int.cast_id, one_pow, mul_one, sub_self] at h
  rw [h]
  split_ifs with hz0
  · subst hz0
    rw [Nat.sub_zero, pow_zero, mul_one, add_comm]
  · rw [zero_pow hz0, mul_zero]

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
