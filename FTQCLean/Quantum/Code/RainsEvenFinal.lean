/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsEven

/-!
# Rains' length bound for even distance: the assembly
-/

open Finset PowerSeries

namespace RainsEven

open QCode.RainsGeneral

/-- The generating polynomial `kgen n z` as a power series over `ℚ`. -/
theorem coeff_kser (n z j : ℕ) :
    coeff j ((1 + C (3 : ℚ) * X) ^ (n - z) * (1 - X) ^ z) = ((kgen n z).coeff j : ℚ) := by
  have h : ((1 + C (3 : ℚ) * X) ^ (n - z) * (1 - X) ^ z : ℚ⟦X⟧) =
      (((kgen n z).map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧) := by
    simp [kgen, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]
    left
    congr 3; exact (Polynomial.coe_C 3).symm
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

/-- `Dm(i) = ∏_{k=t+1}^{3t+1} (i − 2k)`. -/
def Dm (t i : ℕ) : ℚ := ∏ k ∈ Ico (t + 1) (3 * t + 2), ((i : ℚ) - 2 * k)

/-- `Dp(i) = ∏_{k=t+1}^{3t+1} (i − 2k − 1)`. -/
def Dp (t i : ℕ) : ℚ := ∏ k ∈ Ico (t + 1) (3 * t + 2), ((i : ℚ) - 2 * k - 1)

theorem binomialSeries_succ (a : ℚ) :
    binomialSeries ℚ (a + 1) = binomialSeries ℚ a * (1 + X) := by
  rw [show a + 1 = a + ((1 : ℕ) : ℚ) by simp, binomialSeries_add, binomialSeries_nat, pow_one]

theorem wB_coeff (t j : ℕ) (hj : j ≤ 2 * t + 1) :
    (wB t j : ℚ) = (sc t : ℚ) *
      coeff (2 * t + 1 - j) ((C (1 : ℚ) + C 1 * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹) := by
  rw [coeff_seriesB, wB, ite_eq_left hj]
  push_cast; ring

theorem wS_coeff (t j : ℕ) (hj : j ≤ 2 * t + 1) :
    (wS t j : ℚ) = (sc t : ℚ) *
      coeff (2 * t + 1 - j) ((C (0 : ℚ) + C 2 * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹) := by
  rw [coeff_seriesS, wS]
  by_cases h : (2 * t + 1 - j) % 2 = 1
  · rw [ite_eq_left ⟨hj, h⟩, ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]; simp

theorem pair_kgen (t i : ℕ) (w : ℕ → ℤ) (p₀ p₁ : ℚ) (hw0 : ∀ j, 2 * t + 1 < j → w j = 0)
    (hw : ∀ j ≤ 2 * t + 1, (w j : ℚ) = (sc t : ℚ) *
      coeff (2 * t + 1 - j) ((C p₀ + C p₁ * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹)) :
    (pair (6 * t + 3) w (kgen (6 * t + 3) i) : ℚ) = (sc t : ℚ) *
      coeff (2 * t + 1) ((C p₀ + C p₁ * X) * ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹ *
        (1 + C 3 * X) ^ (6 * t + 3 - i) * (1 - X) ^ i) := by
  rw [pair_eq_coeff (by omega) w _ _ _ _ (coeff_kser _ _) hw0 hw, mul_assoc (_ * _)]

/-- (IB'): `∑_j wB_j K_j(i) = −2^{n−2} (Dp + Dm)(i)` at `n = 6t + 3`. -/
theorem pair_wB (t i : ℕ) (hi : i ≤ 6 * t + 3) :
    (pair (6 * t + 3) (wB t) (kgen (6 * t + 3) i) : ℚ) = -2 ^ (6 * t + 1) * (Dp t i + Dm t i) := by
  rw [pair_kgen t i (wB t) 1 1 (fun j hj => by simp [wB, Nat.not_le.2 hj]) (wB_coeff t),
    coeff_lhs_even_eq t i hi, Dp, Dm, prod_dp, prod_dm,
    show (i : ℚ) - 2 * t - 1 = ((i : ℚ) - 2 * t - 2) + 1 by ring, binomialSeries_succ]
  set B := binomialSeries ℚ ((i : ℚ) - 2 * t - 2)
  have hL : (C (1 : ℚ) * d4 - C 1 * X) * B * w2 ^ (2 * t + 2) =
      C 2 * (B * w2 ^ (2 * t + 2) + B * (1 + X) * w2 ^ (2 * t + 2)) := by
    simp only [d4, map_ofNat, map_one]; ring
  rw [hL, coeff_C_mul, map_add, sc]
  push_cast
  ring

/-- (IS'): `∑_j wS_j K_j(i) = 2^{n−2} (Dm − Dp)(i)` at `n = 6t + 3`. -/
theorem pair_wS (t i : ℕ) (hi : i ≤ 6 * t + 3) :
    (pair (6 * t + 3) (wS t) (kgen (6 * t + 3) i) : ℚ) = 2 ^ (6 * t + 1) * (Dm t i - Dp t i) := by
  rw [pair_kgen t i (wS t) 0 2 (fun j hj => by simp [wS, Nat.not_le.2 hj]) (wS_coeff t),
    coeff_lhs_even_eq t i hi, Dp, Dm, prod_dp, prod_dm,
    show (i : ℚ) - 2 * t - 1 = ((i : ℚ) - 2 * t - 2) + 1 by ring, binomialSeries_succ]
  set B := binomialSeries ℚ ((i : ℚ) - 2 * t - 2)
  have hL : (C (0 : ℚ) * d4 - C 2 * X) * B * w2 ^ (2 * t + 2) =
      C (-2) * (B * (1 + X) * w2 ^ (2 * t + 2) - B * w2 ^ (2 * t + 2)) := by
    simp only [map_zero, map_neg, map_ofNat]; ring
  rw [hL, coeff_C_mul, map_sub, sc]
  push_cast
  ring

end RainsEven
