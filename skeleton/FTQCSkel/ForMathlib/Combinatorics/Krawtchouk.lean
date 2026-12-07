/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Krawtchouk polynomials

The Krawtchouk polynomial of degree `j` for words of length `n` over an alphabet of `c + 1`
letters is `K_j(z) = ∑ m, (-1) ^ m * c ^ (j - m) * (z choose m) * ((n - z) choose (j - m))`.
It is the sum of the values of a "character-like" kernel over the words of weight `j`,
evaluated at a word of weight `z`; this single fact gives the MacWilliams identity for
classical linear codes (`c + 1` the size of the field) and the quantum MacWilliams identity
(`c = 3`, the kernel being the commutation sign of two Pauli operators).

Source: Gottesman, Section 7.4, equations (7.79) and (7.80), p. 120 (the case `c = 3`).

## Main definitions

* `krawtchouk c n j z : ℤ`.

## Main statements

* `krawtchouk_generating`: `∑ j ≤ n, K_j(z) X ^ j = (1 + c X) ^ (n - z) * (1 - X) ^ z`.
* `sum_prod_eq_krawtchouk`: the sum of a multiplicative kernel over the words of weight `j`.
-/

open Finset Polynomial

/-- The Krawtchouk polynomial of degree `j`, for length `n` and `c + 1` letters, at the point
`z` (Gottesman, equation (7.79), p. 120, where `c = 3`). -/
def krawtchouk (c n j z : ℕ) : ℤ :=
  ∑ m ∈ range (j + 1),
    (-1) ^ m * (c : ℤ) ^ (j - m) * (z.choose m : ℤ) * ((n - z).choose (j - m) : ℤ)

@[simp]
theorem krawtchouk_zero_left (c n z : ℕ) : krawtchouk c n 0 z = 1 := by
  simp [krawtchouk]

-- SKEL unit=formathlib.krawtchouk size=S route=only the term m = 0 survives since 0.choose m = 0
/-- The value at `z = 0` is the number of words of weight `j`
(Gottesman, equation (7.79), p. 120, where `c = 3`). -/
theorem krawtchouk_zero_right (c n j : ℕ) :
    krawtchouk c n j 0 = (c : ℤ) ^ j * (n.choose j : ℤ) := by
  sorry

-- SKEL unit=formathlib.krawtchouk size=M route=binomial expansion of both factors, Cauchy product
/-- The generating function of the Krawtchouk polynomials
(Gottesman, equation (7.80), p. 120, where `c = 3`). -/
theorem krawtchouk_generating (c n z : ℕ) (hz : z ≤ n) :
    ∑ j ∈ range (n + 1), Polynomial.C (krawtchouk c n j z) * X ^ j =
      (1 + Polynomial.C (c : ℤ) * X) ^ (n - z) * (1 - X) ^ z := by
  sorry

-- SKEL unit=formathlib.krawtchouk size=M route=compare coefficients of the two generating functions
/-- The symmetry of the Krawtchouk polynomials:
`c ^ i * (n choose i) * K_j(i) = c ^ j * (n choose j) * K_i(j)`
(a consequence of Gottesman, equation (7.80), p. 120). -/
theorem krawtchouk_symm (c n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (c : ℤ) ^ i * (n.choose i : ℤ) * krawtchouk c n j i =
      (c : ℤ) ^ j * (n.choose j : ℤ) * krawtchouk c n i j := by
  sorry

section KernelSum

variable {α ι R : Type*} [Fintype α] [DecidableEq α] [Zero α] [Fintype ι] [DecidableEq ι]
  [CommRing R]

-- SKEL unit=formathlib.krawtchouk size=L route=sum over the supports T of y, product over T
/-- The kernel sum behind the MacWilliams identities. Let `f` be a function of two letters
with `f 0 b = 1`, `f a 0 = 1`, and `∑ b, f a b = 0` for every nonzero `a`. Then for a word `x`
of weight `z`, the sum over the words `y` of weight `j` of `∏ k, f (x k) (y k)` is the
Krawtchouk polynomial `K_j(z)` with `c + 1` the number of letters (Gottesman, proof of
Theorem 7.8, pp. 119 to 120, where the letters are the four one-qubit Pauli operators and `f`
is the commutation sign). -/
theorem sum_prod_eq_krawtchouk (f : α → α → R) (hf0 : ∀ b, f 0 b = 1) (hf0' : ∀ a, f a 0 = 1)
    (hf : ∀ a, a ≠ 0 → ∑ b, f a b = 0) (x : ι → α) (j : ℕ) :
    ∑ y : ι → α with hammingNorm y = j, ∏ k, f (x k) (y k) =
      (krawtchouk (Fintype.card α - 1) (Fintype.card ι) j (hammingNorm x) : R) := by
  sorry

end KernelSum
