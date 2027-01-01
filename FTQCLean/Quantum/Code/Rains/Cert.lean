/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.LHS
import FTQCLean.Quantum.Code.Rains.Lift
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Rains' certificates for every `t`: shared lemmas

* `PowerSeries.coeff_invOneSubSq`: `[X^{2l}] (1 − X²)^{−(d+1)} = C(d + l, d)`, and the odd
  coefficients are `0`.
* `QCode.RainsGeneral.coeff_kser`: `kgen n z` as a rational power series.
* `QCode.RainsGeneral.pair_eq_coeff`: pairing a weight read from a series `c · S` against the
  Krawtchouk polynomials is one coefficient of a product.
-/

open Finset PowerSeries

namespace PowerSeries

theorem invOneSubSq_eq (d : ℕ) :
    ((1 - X ^ 2 : ℚ⟦X⟧) ^ (d + 1))⁻¹ = expand 2 two_ne_zero ((mk 1 : ℚ⟦X⟧) ^ (d + 1)) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← expand_X, ← map_one (expand 2 two_ne_zero),
    ← map_sub, ← map_pow, ← map_mul, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow, map_one]
  exact two_ne_zero

theorem coeff_invOneSubSq (d r : ℕ) :
    coeff r (((1 - X ^ 2 : ℚ⟦X⟧) ^ (d + 1))⁻¹) =
      if 2 ∣ r then ((d + r / 2).choose d : ℚ) else 0 := by
  rw [invOneSubSq_eq, coeff_expand, mk_one_pow_eq_mk_choose_add, coeff_mk]

end PowerSeries

namespace QCode.RainsGeneral

/-- The generating polynomial `kgen n z` as a power series over `ℚ`. -/
theorem coeff_kser (n z j : ℕ) :
    coeff j ((1 + C (3 : ℚ) * X) ^ (n - z) * (1 - X) ^ z) = ((kgen n z).coeff j : ℚ) := by
  have h : ((1 + C (3 : ℚ) * X) ^ (n - z) * (1 - X) ^ z : ℚ⟦X⟧) =
      (((kgen n z).map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧) := by
    rw [kgen, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
    simp only [eq_intCast, Int.cast_ofNat]
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_map]
  simp

/-- Pairing a weight read from a series against `P` is a coefficient of a product. -/
theorem pair_eq_coeff {N M : ℕ} (hM : M ≤ N) (w : ℕ → ℤ) (c : ℚ) (S K : ℚ⟦X⟧)
    (P : Polynomial ℤ) (hK : ∀ j, coeff j K = (P.coeff j : ℚ)) (hw0 : ∀ j, M < j → w j = 0)
    (hw : ∀ j ≤ M, (w j : ℚ) = c * coeff (M - j) S) :
    (pair N w P : ℚ) = c * coeff M (S * K) := by
  have hsub : range (M + 1) ⊆ range (N + 1) := range_subset_range.2 (by omega)
  rw [pair, ← sum_subset hsub fun j _ hj => by
    rw [hw0 j (by simpa using hj), zero_mul]]
  rw [mul_comm S, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a K * coeff b S), mul_sum]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  rw [hw j (by simpa [Nat.lt_succ_iff] using hj), hK]
  ring

end QCode.RainsGeneral
