/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Stirling numbers of the first kind and the rising factorial

Mathlib defines the unsigned Stirling numbers of the first kind `c(n, k)` by the recurrence
`c(n+1, k+1) = n c(n, k+1) + c(n, k)`. They are the coefficients of the rising factorial:
`x (x + 1) ⋯ (x + n - 1) = ∑ₖ c(n, k) xᵏ`.

## Main results

* `StirlingFirstPoly.coeff_ascPochhammer`: `[xᵏ] x^{(n)} = c(n, k)`.
* `StirlingFirstPoly.ascPochhammer_eq_sum`: `x^{(n)} = ∑_{k ≤ n} c(n, k) xᵏ`.
* `StirlingFirstPoly.sum_stirlingFirst`: `∑ₖ c(n, k) = n!` (evaluate at `x = 1`).
* `StirlingFirstPoly.sum_neg_one_pow_stirlingFirst`: `∑ₖ (-1)ᵏ c(n, k) = 0` for `n ≥ 2`
  (evaluate at `x = -1`).

## References

* D. E. Knuth, *The Art of Computer Programming, Vol. 1*, §1.2.6.
-/

open Polynomial Finset

namespace StirlingFirstPoly

/-- **The coefficients of the rising factorial are the Stirling numbers of the first kind.** -/
theorem coeff_ascPochhammer (n k : ℕ) :
    (ascPochhammer ℕ n).coeff k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, ← C_eq_natCast, coeff_mul_C]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero, ih, zero_add, Nat.stirlingFirst_succ_zero]
      cases n with
      | zero => simp
      | succ n => rw [Nat.stirlingFirst_succ_zero, zero_mul]
    | succ k =>
      rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ, Nat.cast_id]
      ring

/-- `x^{(n)} = ∑_{k ≤ n} c(n, k) xᵏ`. -/
theorem ascPochhammer_eq_sum (n : ℕ) :
    ascPochhammer ℕ n = ∑ k ∈ range (n + 1), C (Nat.stirlingFirst n k) * X ^ k := by
  ext k
  rw [finsetSum_coeff, coeff_ascPochhammer]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · exact Nat.stirlingFirst_eq_zero_of_lt (by omega)

/-- **`∑ₖ c(n, k) = n!`.** -/
theorem sum_stirlingFirst (n : ℕ) :
    ∑ k ∈ range (n + 1), Nat.stirlingFirst n k = n.factorial := by
  have h := ascPochhammer_eval_one ℕ n
  rw [ascPochhammer_eq_sum, eval_finsetSum] at h
  simpa using h

/-- The coefficients of the integer rising factorial. -/
theorem ascPochhammer_int_eq_sum (n : ℕ) :
    ascPochhammer ℤ n = ∑ k ∈ range (n + 1), C (Nat.stirlingFirst n k : ℤ) * X ^ k := by
  rw [← ascPochhammer_map (Nat.castRingHom ℤ), ascPochhammer_eq_sum, Polynomial.map_sum]
  simp

/-- **`∑ₖ (-1)ᵏ c(n, k) = 0`** for `n ≥ 2`. -/
theorem sum_neg_one_pow_stirlingFirst {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * Nat.stirlingFirst n k = 0 := by
  have h := ascPochhammer_eval_neg_natCast_of_lt (R := ℤ) (n := n) (k := 1) (by omega)
  rw [ascPochhammer_int_eq_sum, eval_finsetSum] at h
  simpa [mul_comm] using h

end StirlingFirstPoly
