/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.ComputeDegree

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
* `sum_krawtchouk_mul_pow`: its homogeneous form over a commutative ring,
  `∑ j ≤ n, K_j(z) x ^ (n - j) y ^ j = (x + c y) ^ (n - z) * (x - y) ^ z`.
* `enumerator_eq_of_krawtchouk`: a Krawtchouk relation between two sequences as an identity
  between their homogeneous enumerators.
* `sum_krawtchouk`: `∑ j ≤ n, K_j(z) = (c + 1) ^ n` for `z = 0`, and `0` for `0 < z ≤ n`.
* `sum_prod_eq_krawtchouk`: the sum of a multiplicative kernel over the words of weight `j`.
* `krawtchouk_symm`: `c ^ i * (n choose i) * K_j(i) = c ^ j * (n choose j) * K_i(j)`, by
  counting a double kernel sum in two orders.
-/

open Finset Polynomial

/-- The Krawtchouk polynomial of degree `j`, for length `n` and `c + 1` letters, at the point
`z` (Gottesman, equation (7.79), p. 120, where `c = 3`). -/
def krawtchouk (c n j z : ℕ) : ℤ :=
  ∑ m ∈ range (j + 1),
    (-1) ^ m * (c : ℤ) ^ (j - m) * (z.choose m : ℤ) * ((n - z).choose (j - m) : ℤ)

/-- The Krawtchouk polynomial of degree zero is `1`. -/
@[simp]
theorem krawtchouk_zero_left (c n z : ℕ) : krawtchouk c n 0 z = 1 := by
  simp [krawtchouk]

/-- The value at `z = 0` is the number of words of weight `j`
(Gottesman, equation (7.79), p. 120, where `c = 3`). -/
theorem krawtchouk_zero_right (c n j : ℕ) :
    krawtchouk c n j 0 = (c : ℤ) ^ j * (n.choose j : ℤ) := by
  simp [krawtchouk, sum_range_succ']

/-- The coefficients of `(C x + C a * X) ^ k` are `a ^ i * x ^ (k - i) * (k choose i)`. -/
theorem Polynomial.coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (x a : R) (k i : ℕ) :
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

/-- The coefficients of `(1 + a X) ^ k` are `a ^ i * (k choose i)`. -/
theorem Polynomial.coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (k i : ℕ) :
    ((1 + C a * X) ^ k).coeff i = a ^ i * (k.choose i : R) := by
  simpa using coeff_C_add_C_mul_X_pow 1 a k i

/-- The Krawtchouk polynomial `K_j(z)` is the coefficient of `X ^ j` in
`(1 + c X) ^ (n - z) * (1 - X) ^ z`. -/
theorem krawtchouk_eq_coeff (c n j z : ℕ) :
    krawtchouk c n j z = ((1 + C (c : ℤ) * X) ^ (n - z) * (1 - X) ^ z).coeff j := by
  have h : (1 - X : ℤ[X]) = 1 + C (-1) * X := by simp [sub_eq_add_neg]
  rw [h, coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    krawtchouk]
  refine sum_congr rfl fun m _ => ?_
  simp only [Prod.swap, coeff_one_add_C_mul_X_pow]
  ring

/-- The generating function of the Krawtchouk polynomials
(Gottesman, equation (7.80), p. 120, where `c = 3`). -/
theorem krawtchouk_generating (c n z : ℕ) (hz : z ≤ n) :
    ∑ j ∈ range (n + 1), Polynomial.C (krawtchouk c n j z) * X ^ j =
      (1 + Polynomial.C (c : ℤ) * X) ^ (n - z) * (1 - X) ^ z := by
  simp_rw [krawtchouk_eq_coeff]
  refine (as_sum_range_C_mul_X_pow' _ ?_).symm
  have h1 : ((1 + C (c : ℤ) * X) ^ (n - z)).natDegree ≤ n - z := by compute_degree
  have h2 : ((1 - X : ℤ[X]) ^ z).natDegree ≤ z := by compute_degree
  have := natDegree_mul_le.trans (add_le_add h1 h2)
  omega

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

section KernelSum

variable {α ι R : Type*} [Fintype α] [DecidableEq α] [Zero α] [Fintype ι] [DecidableEq ι]
  [CommRing R]

/-- Splitting off the letter `0`: `∑ b, g b X ^ [b ≠ 0] = g 0 + (∑ b ≠ 0, g b) X`. -/
theorem sum_C_mul_X_pow_ite_ne_zero (g : α → R) :
    ∑ b, C (g b) * X ^ (if b ≠ 0 then 1 else 0) =
      C (g 0) + C (∑ b ∈ univ.erase 0, g b) * X := by
  rw [← add_sum_erase _ _ (mem_univ 0), map_sum, sum_mul]
  simp only [ne_eq, not_true_eq_false, ite_false, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  simp [ne_of_mem_erase hb]

/-- The one-letter factor of the kernel sum: summing `f a b X ^ [b ≠ 0]` over the letters `b`
gives `1 + c X` when `a = 0` and `1 - X` otherwise, where `c + 1` is the number of letters. -/
theorem sum_C_mul_X_pow_ite_ne_zero_eq (f : α → α → R) (hf0 : ∀ b, f 0 b = 1)
    (hf0' : ∀ a, f a 0 = 1) (hf : ∀ a, a ≠ 0 → ∑ b, f a b = 0) (a : α) :
    ∑ b, C (f a b) * X ^ (if b ≠ 0 then 1 else 0) =
      if a = 0 then 1 + C ((Fintype.card α - 1 : ℕ) : R) * X else 1 - X := by
  rw [sum_C_mul_X_pow_ite_ne_zero, hf0']
  split_ifs with ha
  · subst ha
    simp [hf0, card_erase_of_mem]
  · have h := hf a ha
    rw [← add_sum_erase _ _ (mem_univ 0), hf0'] at h
    rw [eq_neg_of_add_eq_zero_right h, map_neg, map_one, sub_eq_add_neg, neg_one_mul]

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
  set c := Fintype.card α - 1
  have hP : ∑ y : ι → α, C (∏ k, f (x k) (y k)) * X ^ hammingNorm y =
      ((1 + C (c : ℤ) * X) ^ (Fintype.card ι - hammingNorm x) * (1 - X) ^ hammingNorm x).map
        (Int.castRingHom R) := by
    have hy : ∀ y : ι → α, C (∏ k, f (x k) (y k)) * X ^ hammingNorm y =
        ∏ k, C (f (x k) (y k)) * X ^ (if y k ≠ 0 then 1 else 0) := by
      intro y
      rw [prod_mul_distrib, map_prod, prod_pow_eq_pow_sum, hammingNorm, card_filter]
    rw [sum_congr rfl fun y _ => hy y,
      ← Fintype.prod_sum fun k b => C (f (x k) b) * X ^ (if b ≠ 0 then 1 else 0)]
    simp_rw [sum_C_mul_X_pow_ite_ne_zero_eq f hf0 hf0' hf, prod_ite, prod_const, hammingNorm]
    rw [← card_compl, compl_filter]
    simp [Polynomial.map_pow, c]
  have := congrArg (fun p => p.coeff j) hP
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_map, ← krawtchouk_eq_coeff] at this
  rw [sum_filter]
  simpa [eq_comm] using this

/-- The double kernel sum over the words `x` of weight `i` and `y` of weight `j` equals
`K_i(0) * K_j(i)`. -/
theorem sum_sum_prod_eq_krawtchouk_mul (f : α → α → R) (hf0 : ∀ b, f 0 b = 1)
    (hf0' : ∀ a, f a 0 = 1) (hf : ∀ a, a ≠ 0 → ∑ b, f a b = 0) (i j : ℕ) :
    ∑ x : ι → α with hammingNorm x = i, ∑ y : ι → α with hammingNorm y = j,
        ∏ k, f (x k) (y k) =
      (krawtchouk (Fintype.card α - 1) (Fintype.card ι) i 0 : R) *
        krawtchouk (Fintype.card α - 1) (Fintype.card ι) j i := by
  have h0 := sum_prod_eq_krawtchouk f hf0 hf0' hf (0 : ι → α) i
  simp only [Pi.zero_apply, hf0, prod_const_one, hammingNorm_zero] at h0
  rw [← h0, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_prod_eq_krawtchouk f hf0 hf0' hf, (mem_filter.1 hx).2, one_mul]

end KernelSum

/-- The symmetric kernel on `c + 1` letters used to prove `krawtchouk_symm`: it is `1` when
one of the letters is `0`, `-1` on equal nonzero letters, and `0` otherwise. -/
def krawtchoukKernel (c : ℕ) (a b : Fin (c + 1)) : ℤ :=
  if a = 0 ∨ b = 0 then 1 else if a = b then -1 else 0

/-- Each row of `krawtchoukKernel` indexed by a nonzero letter sums to zero. -/
theorem sum_krawtchoukKernel {c : ℕ} {a : Fin (c + 1)} (ha : a ≠ 0) :
    ∑ b, krawtchoukKernel c a b = 0 := by
  have h : ∀ b, krawtchoukKernel c a b = (if b = 0 then 1 else 0) + (if a = b then -1 else 0) := by
    intro b
    by_cases hb : b = 0 <;> simp [krawtchoukKernel, ha, hb]
  simp [h, sum_add_distrib]


-- The identity holds for all `i` and `j`; the bounds `i ≤ n` and `j ≤ n` are not used.
set_option linter.unusedVariables false in
/-- The symmetry of the Krawtchouk polynomials:
`c ^ i * (n choose i) * K_j(i) = c ^ j * (n choose j) * K_i(j)`
(a consequence of Gottesman, equation (7.80), p. 120). -/
theorem krawtchouk_symm (c n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (c : ℤ) ^ i * (n.choose i : ℤ) * krawtchouk c n j i =
      (c : ℤ) ^ j * (n.choose j : ℤ) * krawtchouk c n i j := by
  have hf0 : ∀ b, krawtchoukKernel c 0 b = 1 := by simp [krawtchoukKernel]
  have hf0' : ∀ a, krawtchoukKernel c a 0 = 1 := by simp [krawtchoukKernel]
  have hsymm : ∀ a b, krawtchoukKernel c a b = krawtchoukKernel c b a := by
    intro a b
    unfold krawtchoukKernel
    by_cases h : a = b
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, or_comm]
  have key := fun i j => sum_sum_prod_eq_krawtchouk_mul (ι := Fin n) (krawtchoukKernel c) hf0
    hf0' (fun _ => sum_krawtchoukKernel) i j
  simp only [Fintype.card_fin, add_tsub_cancel_right, Int.cast_id, krawtchouk_zero_right] at key
  rw [← key, ← key, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => prod_congr rfl fun _ _ => hsymm _ _
