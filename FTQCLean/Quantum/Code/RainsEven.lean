/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsEvenLHS
import FTQCLean.Quantum.Code.RainsLift
import FTQCLean.Quantum.Code.RainsCert

/-!
# Rains' length bound for even distance, for every qubit code

E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001; IEEE Trans. Inf. Theory 45 (1999)),
Theorem 15, the case `l = 5`: there is no `((n, K, 2t + 2))` qubit code with `K ≥ 2` and
`n ≤ 6t + 3` (`QCode.six_mul_add_four_le_card_of_distGE_even`). Impure and nonadditive codes are
included. The paper gives no proof ("Also from [6]"); this is the proof of
`docs/research/rains_thm15_proof.md` §9.

**The certificate** at `n = 6t + 3`, `r = n − 1`. Put `Dm(i) = ∏_{k=t+1}^{3t+1} (i − 2k)` and
`Dp(i) = ∏_{k=t+1}^{3t+1} (i − 2k − 1)`. Let `wB`, `wS` be the integer weights whose generating
series are `2^{2t}(2t+1)!` times `(1+X)(1−X²)^{−2t−2}` and `2X(1−X²)^{−2t−2}`, read from the top
index `2t + 1` (`RainsEven.wB`, `RainsEven.wS`). Then:
* `∑_j wB_j K_j(i) = −2^{n−2}(Dp + Dm)(i)` and `∑_j wS_j K_j(i) = 2^{n−2}(Dm − Dp)(i)`. This is
  the change of variables `X ↦ −X/(4+3X)` (`PowerSeries.coeff_lhs_even_eq`), then `X ↦ X(2+X)`
  on the binomial series (`PowerSeries.coeff_binomialSeries_eq`).
* Hence the weights of the shadow program are `2^{n−1}(−Dm(i) − wB_i)` for even `i` and
  `2^{n−1}(−Dp(i) − wB_i)` for odd `i`. They are `2^{n−1} · 2^{2t}(3t+1−m)!/(t−m)! ≥ 0` for
  `i ∈ {2m, 2m+1}` with `m ≤ t`, and `0` beyond.
* Shorter lengths follow by the padding lift `QCode.not_distGE_of_lift_le`.
-/

open Finset PowerSeries

namespace RainsEven

/-! ### The products as binomial coefficients -/

/-- `∏_{k=t+1}^{3t+1} (i − 2k) = 2^{2t+2} (2t+1)! [X^{2t+1}] (1+X)^{i−2t−1} (2+X)^{−2t−2}`. -/
theorem prod_dm (t : ℕ) (i : ℚ) :
    ∏ k ∈ Ico (t + 1) (3 * t + 2), (i - 2 * k) = 2 ^ (2 * t + 2) * (2 * t + 1).factorial *
      coeff (2 * t + 1) (binomialSeries ℚ (i - 2 * t - 1) * w2 ^ (2 * t + 2)) := by
  rw [prod_Ico_eq_prod_range, show 3 * t + 2 - (t + 1) = 2 * t + 1 by omega]
  have h1 : ∀ j ∈ range (2 * t + 1), (i - 2 * ((t + 1 + j : ℕ) : ℚ)) =
      2 * ((i / 2 - t - 1) - j) := fun j _ => by push_cast; ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range,
    ← coeff_binomialSeries_mul_factorial, coeff_binomialSeries_eq,
    show 2 * (i / 2 - t - 1) + 1 = i - 2 * t - 1 by ring, pow_succ]
  ring

/-- `∏_{k=t+1}^{3t+1} (i − 2k − 1) = 2^{2t+2} (2t+1)! [X^{2t+1}] (1+X)^{i−2t−2} (2+X)^{−2t−2}`. -/
theorem prod_dp (t : ℕ) (i : ℚ) :
    ∏ k ∈ Ico (t + 1) (3 * t + 2), (i - 2 * k - 1) = 2 ^ (2 * t + 2) * (2 * t + 1).factorial *
      coeff (2 * t + 1) (binomialSeries ℚ (i - 2 * t - 2) * w2 ^ (2 * t + 2)) := by
  rw [prod_Ico_eq_prod_range, show 3 * t + 2 - (t + 1) = 2 * t + 1 by omega]
  have h1 : ∀ j ∈ range (2 * t + 1), (i - 2 * ((t + 1 + j : ℕ) : ℚ) - 1) =
      2 * (((i - 1) / 2 - t - 1) - j) := fun j _ => by push_cast; ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range,
    ← coeff_binomialSeries_mul_factorial, coeff_binomialSeries_eq,
    show 2 * ((i - 1) / 2 - t - 1) + 1 = i - 2 * t - 2 by ring, pow_succ]
  ring

/-! ### The generating series of the weights -/

/-- The coefficients of `(1 − X²)^{−(d+1)}`. -/
theorem coeff_inv_one_sub_X_sq_pow (d r : ℕ) :
    coeff r (((1 - X ^ 2 : ℚ⟦X⟧) ^ (d + 1))⁻¹) =
      if 2 ∣ r then ((d + r / 2).choose d : ℚ) else 0 := by
  have h : ((1 - X ^ 2 : ℚ⟦X⟧) ^ (d + 1))⁻¹ = expand 2 two_ne_zero ((mk 1 : ℚ⟦X⟧) ^ (d + 1)) := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← expand_X,
      ← map_one (expand 2 two_ne_zero), ← map_sub, ← map_pow, ← map_mul, ← mul_pow,
      mk_one_mul_one_sub_eq_one, one_pow, map_one]
    exact two_ne_zero
  rw [h, coeff_expand, mk_one_pow_eq_mk_choose_add, coeff_mk]

/-- `b_r = C(2t+1+⌊r/2⌋, 2t+1)`, the coefficients of `(1+X)(1−X²)^{−2t−2}`. -/
def bc (t r : ℕ) : ℕ := (2 * t + 1 + r / 2).choose (2 * t + 1)

theorem coeff_E (t r : ℕ) :
    coeff r (((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹) =
      if 2 ∣ r then ((2 * t + 1 + r / 2).choose (2 * t + 1) : ℚ) else 0 :=
  coeff_inv_one_sub_X_sq_pow (2 * t + 1) r

theorem coeff_seriesB (t r : ℕ) :
    coeff r ((C (1 : ℚ) + C 1 * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹) = (bc t r : ℚ) := by
  rw [map_one, one_mul, add_mul, one_mul, map_add, coeff_E]
  rcases r with _ | r
  · simp [bc]
  rw [coeff_succ_X_mul, coeff_E, bc]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ 2 ∣ k + k + 1 := by omega
    have h2 : 2 ∣ k + k := ⟨k, by ring⟩
    simp only [h1, h2, ite_true, ite_false, zero_add]
    rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]
  · have h1 : 2 ∣ 2 * k + 1 + 1 := ⟨k + 1, by ring⟩
    have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
    simp only [h1, h2, ite_true, ite_false, add_zero]

theorem coeff_seriesS (t r : ℕ) :
    coeff r ((C (0 : ℚ) + C 2 * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹) =
      if r % 2 = 1 then 2 * (bc t r : ℚ) else 0 := by
  rw [map_zero, zero_add, mul_assoc, coeff_C_mul]
  rcases r with _ | r
  · simp
  rw [coeff_succ_X_mul, coeff_E, bc]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) % 2 = 1 := by omega
    have h2 : 2 ∣ k + k := ⟨k, by ring⟩
    simp only [h1, h2, ite_true]
    rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]
  · have h1 : ¬ (2 * k + 1 + 1) % 2 = 1 := by omega
    have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
    simp only [h1, h2, ite_false, mul_zero]

/-! ### The integer weights -/

/-- The scale `2^{2t}(2t+1)!`. -/
def sc (t : ℕ) : ℕ := 2 ^ (2 * t) * (2 * t + 1).factorial

/-- `wB_j = 2^{2t}(2t+1)! b_{2t+1−j}` for `j ≤ 2t+1`, else `0`. -/
def wB (t j : ℕ) : ℤ := if j ≤ 2 * t + 1 then (sc t * bc t (2 * t + 1 - j) : ℕ) else 0

/-- `wS_j = 2^{2t}(2t+1)! · 2 b_{2t+1−j}` for even `j ≤ 2t`, else `0`. -/
def wS (t j : ℕ) : ℤ :=
  if j ≤ 2 * t + 1 ∧ (2 * t + 1 - j) % 2 = 1 then (2 * sc t * bc t (2 * t + 1 - j) : ℕ) else 0

end RainsEven
