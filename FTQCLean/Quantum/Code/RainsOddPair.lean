/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsEvenFinal
import FTQCLean.Quantum.Code.RainsKernel

/-!
# Rains' length bound for odd distance: the Krawtchouk sums (step D2)

Step D2 of `docs/research/rains_lean_plan.md` ("Status"), for E. M. Rains, *Quantum shadow
enumerators* (quant-ph/9611001), Theorem 15, odd distance, at `n = 6t − 2`. Let `w` be a weight
read from `c · (P E)`, with `c = 2^{2t−1}(2t−1)!`, `E = (1 − X²)^{−(2t+1)}` and a cubic `P`:
`w_j = c [X^{2t−j}] P E` for `j ≤ 2t` and `w_j = 0` beyond. Then:

* for `P = Pb = t + (5t−3)X + tX² − (3t−3)X³`,
  `∑_j w_j K_j(i) = 2^{n−2}(Dp + Dm)(i)` (`RainsOdd.pair_v`);
* for `P = Pu = 3(t−1)X + 2tX² − 3(3t−1)X³`,
  `∑_j w_j K_j(i) = 2^{n−2}(Dp − Dm)(i)` (`RainsOdd.pair_u`).

Here `Dm(i) = (2i − 5t) ∏_{k=t+1}^{3t−1}(i − 2k)` and
`Dp(i) = (2i − 15t + 8) ∏_{k=t}^{3t−2}(i − 2k − 1)`.

The proof chains `PowerSeries.coeff_lhs_eq` (`X ↦ −X/(4+3X)`), `PowerSeries.rhs_identity` with
`PowerSeries.hR_plus` (resp. `hR_minus`), and `PowerSeries.prod_dp`, `PowerSeries.prod_dm`. The
closed forms of the weights (D1) and the final bound (D3) are not here.
-/

open Finset PowerSeries

namespace RainsOdd

open QCode.RainsGeneral RainsEven

/-- The Krawtchouk sum of a weight read from `c · (P E)` is a single coefficient. -/
theorem pair_cubic (t : ℕ) (ht : 1 ≤ t) (i : ℕ) (hi : i ≤ 6 * t - 2) (w : ℕ → ℤ)
    (p₀ p₁ p₂ p₃ : ℚ) (hw0 : ∀ j, 2 * t < j → w j = 0)
    (hw : ∀ j ≤ 2 * t, (w j : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial *
      coeff (2 * t - j) ((C p₀ + C p₁ * X + C p₂ * X ^ 2 + C p₃ * X ^ 3) *
        ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹)) :
    (pair (6 * t - 2) w (kgen (6 * t - 2) i) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial * (2 ^ (6 * t - 5) *
        coeff (2 * t) ((C p₀ * d4 ^ 3 - C p₁ * X * d4 ^ 2 + C p₂ * X ^ 2 * d4 - C p₃ * X ^ 3) *
          binomialSeries ℚ ((i : ℚ) - 2 * t - 1) * w2 ^ (2 * t + 1))) := by
  rw [pair_eq_coeff (by omega) w _ _ _ _ (coeff_kser _ _) hw0 hw, ← mul_assoc,
    ← mul_assoc, coeff_lhs_eq t ht i hi]
  ring

theorem two_pow_pred (m : ℕ) (hm : 1 ≤ m) : (2 : ℚ) ^ m = 2 ^ (m - 1) * 2 := by
  rw [← pow_succ]; congr 1; omega

/-- **(IB)** at `n = 6t − 2`: `∑_j v_j K_j(i) = 2^{n−2}(Dp + Dm)(i)`. -/
theorem pair_v (t : ℕ) (ht : 1 ≤ t) (i : ℕ) (hi : i ≤ 6 * t - 2) (w : ℕ → ℤ)
    (hw0 : ∀ j, 2 * t < j → w j = 0)
    (hw : ∀ j ≤ 2 * t, (w j : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial *
      coeff (2 * t - j) ((C (t : ℚ) + C (5 * t - 3 : ℚ) * X + C (t : ℚ) * X ^ 2 +
        C (-(3 * t - 3) : ℚ) * X ^ 3) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹)) :
    (pair (6 * t - 2) w (kgen (6 * t - 2) i) : ℚ) = 2 ^ (6 * t - 4) *
      ((2 * i - 15 * t + 8) * ∏ k ∈ Ico t (3 * t - 1), ((i : ℚ) - 2 * k - 1) +
        (2 * i - 5 * t) * ∏ k ∈ Ico (t + 1) (3 * t), ((i : ℚ) - 2 * k)) := by
  set a : ℚ := (i : ℚ) - 2 * t - 1
  have key := rhs_identity t ht a 1 (10 - 11 * t) (2 - t) _ (hR_plus t ht)
  have hR : (C (t : ℚ) * d4 ^ 3 - C (5 * t - 3 : ℚ) * X * d4 ^ 2 + C (t : ℚ) * X ^ 2 * d4 -
      C (-(3 * t - 3) : ℚ) * X ^ 3) = C (64 * t : ℚ) + C (64 * t + 48 : ℚ) * X +
        C (72 - 8 * t : ℚ) * X ^ 2 + C (24 - 12 * t : ℚ) * X ^ 3 := by
    simp only [d4, map_mul, map_sub, map_add, map_neg, map_natCast, map_ofNat]; ring
  rw [pair_cubic t ht i hi w _ _ _ _ hw0 hw, hR, ← key, prod_dp t ht, prod_dm t ht,
    show (i : ℚ) - 2 * t = a + 1 by ring, two_pow_pred (2 * t) (by omega),
    two_pow_pred (6 * t - 4) (by omega), show 6 * t - 4 - 1 = 6 * t - 5 by omega,
    show (i : ℚ) = a + 2 * t + 1 by simp only [a]; ring]
  ring_nf

/-- **(IS)** at `n = 6t − 2`: `∑_j u_j K_j(i) = 2^{n−2}(Dp − Dm)(i)`. -/
theorem pair_u (t : ℕ) (ht : 1 ≤ t) (i : ℕ) (hi : i ≤ 6 * t - 2) (w : ℕ → ℤ)
    (hw0 : ∀ j, 2 * t < j → w j = 0)
    (hw : ∀ j ≤ 2 * t, (w j : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial *
      coeff (2 * t - j) ((C (0 : ℚ) + C (3 * (t - 1) : ℚ) * X + C (2 * t : ℚ) * X ^ 2 +
        C (-(3 * (3 * t - 1)) : ℚ) * X ^ 3) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹)) :
    (pair (6 * t - 2) w (kgen (6 * t - 2) i) : ℚ) = 2 ^ (6 * t - 4) *
      ((2 * i - 15 * t + 8) * ∏ k ∈ Ico t (3 * t - 1), ((i : ℚ) - 2 * k - 1) -
        (2 * i - 5 * t) * ∏ k ∈ Ico (t + 1) (3 * t), ((i : ℚ) - 2 * k)) := by
  set a : ℚ := (i : ℚ) - 2 * t - 1
  have key := rhs_identity t ht a (-1) (10 - 11 * t) (2 - t) _ (hR_minus t ht)
  have hR : (C (0 : ℚ) * d4 ^ 3 - C (3 * (t - 1) : ℚ) * X * d4 ^ 2 + C (2 * t : ℚ) * X ^ 2 * d4 -
      C (-(3 * (3 * t - 1)) : ℚ) * X ^ 3) = C (48 - 48 * t : ℚ) * X +
        C (72 - 64 * t : ℚ) * X ^ 2 + C (24 - 12 * t : ℚ) * X ^ 3 := by
    simp only [d4, map_mul, map_sub, map_neg, map_natCast, map_ofNat, map_zero, map_one]; ring
  rw [pair_cubic t ht i hi w _ _ _ _ hw0 hw, hR, ← key, prod_dp t ht, prod_dm t ht,
    show (i : ℚ) - 2 * t = a + 1 by ring, two_pow_pred (2 * t) (by omega),
    two_pow_pred (6 * t - 4) (by omega), show 6 * t - 4 - 1 = 6 * t - 5 by omega,
    show (i : ℚ) = a + 2 * t + 1 by simp only [a]; ring]
  ring_nf

end RainsOdd
