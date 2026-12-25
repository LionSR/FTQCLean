/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsEven
import FTQCLean.Quantum.Code.HammingSmall
import FTQCLean.Quantum.Code.RainsFinal

/-!
# Rains' length bound for even distance: the assembly

* `RainsEven.pair_wB`, `RainsEven.pair_wS`: the Krawtchouk sums of the weights of
  `FTQCLean.Quantum.Code.RainsEven` are `−2^{n−2}(Dp + Dm)` and `2^{n−2}(Dm − Dp)` at `n = 6t + 3`.
* `RainsEven.shadowLPWeight_eq`: the weights of the shadow program in closed form.
* `QCode.six_mul_add_four_le_card_of_distGE_even`: Rains, quant-ph/9611001, Theorem 15, even
  distance, for every `t`: the clause `d ≤ 2m + 1` for `l < 5`.
* `QCode.rains_theorem_fifteen`: the whole first sentence of Theorem 15, with the odd case
  `QCode.six_mul_sub_one_le_card_of_distGE`.
-/

open Finset PowerSeries

namespace RainsEven

open QCode.RainsGeneral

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

/-! ### The weights of the shadow program -/

/-- `X_m = 2^{2t}(2t+1)! C(3t+1−m, 2t+1) = 2^{2t}(3t+1−m)!/(t−m)!`. -/
def cf (t m : ℕ) : ℕ := 2 ^ (2 * t) * (2 * t + 1).factorial * (3 * t + 1 - m).choose (2 * t + 1)

theorem Dm_even (t m : ℕ) (hm : m ≤ 3 * t + 1) :
    Dm t (2 * m) = if m ≤ t then -2 * (cf t m : ℚ) else 0 := by
  split_ifs with h
  · rw [Dm, prod_Ico_eq_prod_range, show 3 * t + 2 - (t + 1) = 2 * t + 1 by omega]
    have h1 : ∀ j ∈ range (2 * t + 1), ((2 * m : ℕ) : ℚ) - 2 * ((t + 1 + j : ℕ) : ℚ) =
        (-2) * (((t - m + 1 + j : ℕ) : ℚ)) := fun j _ => by
      push_cast [Nat.cast_sub h]; ring
    rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range, Odd.neg_pow ⟨t, rfl⟩,
      ← Nat.cast_prod,
      ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose,
      show t - m + (2 * t + 1) = 3 * t + 1 - m by omega, cf]
    push_cast
    ring
  · exact prod_eq_zero (mem_Ico.2 ⟨by omega, by omega⟩ : m ∈ Ico (t + 1) (3 * t + 2))
      (by push_cast; ring)

theorem Dp_odd (t m : ℕ) : Dp t (2 * m + 1) = Dm t (2 * m) :=
  prod_congr rfl fun k _ => by push_cast; ring

theorem wB_val (t i : ℕ) : (wB t i : ℚ) = if i / 2 ≤ t then (cf t (i / 2) : ℚ) else 0 := by
  rw [wB]
  split_ifs with h1 h2 h2
  · rw [sc, bc, cf, show (2 * t + 1 - i) / 2 = t - i / 2 by omega,
      show 2 * t + 1 + (t - i / 2) = 3 * t + 1 - i / 2 by omega]
    push_cast; ring
  · omega
  · omega
  · rfl

/-- The weights of the shadow program at `n = 6t + 3`, `r = n − 1`: `2^{n−1} X_{⌊i/2⌋}` for
`i ≤ 2t + 1`, and `0` beyond. -/
theorem shadowLPWeight_eq (t i : ℕ) (hi : i ≤ 6 * t + 3) :
    (StabCode.shadowLPWeight (6 * t + 3) (6 * t + 3 - 1) (wB t) (wS t) i : ℚ) =
      2 ^ (6 * t + 2) * if i / 2 ≤ t then (cf t (i / 2) : ℚ) else 0 := by
  rw [shadowLPWeight_eq_pair _ _ _ _ hi, show 6 * t + 3 - 1 = 6 * t + 2 by omega]
  push_cast
  rw [pair_wB t i hi, pair_wS t i hi, wB_val]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [show 2 * m / 2 = m by omega, Dm_even t m (by omega),
      Even.neg_one_pow ⟨m, by ring⟩]
    split_ifs <;> ring
  · rw [show (2 * m + 1) / 2 = m by omega, Dp_odd, Dm_even t m (by omega),
      Odd.neg_one_pow ⟨m, rfl⟩]
    split_ifs <;> ring

theorem shadowLPWeight_nonneg (t i : ℕ) (hi : i ≤ 6 * t + 3) :
    0 ≤ StabCode.shadowLPWeight (6 * t + 3) (6 * t + 3 - 1) (wB t) (wS t) i := by
  have h := shadowLPWeight_eq t i hi
  have : (0 : ℚ) ≤ StabCode.shadowLPWeight (6 * t + 3) (6 * t + 3 - 1) (wB t) (wS t) i := by
    rw [h]; split_ifs <;> positivity
  exact_mod_cast this

theorem shadowLPWeight_zero_pos (t : ℕ) :
    0 < StabCode.shadowLPWeight (6 * t + 3) (6 * t + 3 - 1) (wB t) (wS t) 0 := by
  have h := shadowLPWeight_eq t 0 (by omega)
  have hc : 0 < cf t 0 := by
    rw [cf]
    exact Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  have : (0 : ℚ) < StabCode.shadowLPWeight (6 * t + 3) (6 * t + 3 - 1) (wB t) (wS t) 0 := by
    rw [h, ite_eq_left (Nat.zero_le _)]; positivity
  exact_mod_cast this

end RainsEven

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **Rains' length bound for even distance, for every `t` and every qubit code** (E. M. Rains,
*Quantum shadow enumerators*, quant-ph/9611001, Theorem 15, the clause `d ≤ 2m + 1` for
`l < 5`): there is no `((n, K, 2t + 2))` code with `K ≥ 2` and `n ≤ 6t + 3`. Impure and
nonadditive codes are included. (With `n = 6m − 1 + l`, `l < 5` means `n ≤ 6m + 3`, so distance
`2m + 2` is excluded. The clause `d ≤ 2m + 2` for `l = 5` is the odd case,
`QCode.six_mul_sub_one_le_card_of_distGE`.)

The certificate is that of `docs/research/rains_thm15_proof.md` §9: the weights
`RainsEven.wB t`, `RainsEven.wS t` at length `6t + 3` (generating series `(1+X)(1−X²)^{−2t−2}`
and `2X(1−X²)^{−2t−2}`), whose shadow-program weights are `2^{6t+2} · 2^{2t}(3t+1−m)!/(t−m)!`
at `i ∈ {2m, 2m+1}`, `m ≤ t`, and `0` beyond (`RainsEven.shadowLPWeight_eq`). Shorter lengths
follow by `QCode.not_distGE_of_lift_le`. -/
theorem six_mul_add_four_le_card_of_distGE_even (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 2)) : 6 * t + 4 ≤ Fintype.card ι := by
  by_contra hlt
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Q.finrank_le_one_of_card_eq_zero h0
    omega
  refine Q.not_distGE_of_lift_le (N := 6 * t + 3) (RainsEven.wB t) (RainsEven.wS t)
    (fun j _ hj => ?_) (fun j _ => ?_) (RainsEven.shadowLPWeight_zero_pos t)
    (fun i hi _ => RainsEven.shadowLPWeight_nonneg t i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
    (by omega) h0 hK hd
  · simp [RainsEven.wB, show ¬ j ≤ 2 * t + 1 by omega]
  · rw [RainsEven.wS]; split_ifs <;> positivity

/-- **Rains, quant-ph/9611001, Theorem 15, first sentence, for every qubit code:**

> If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and
> d ≤ 2m + 2 for l = 5.

Here `m ≥ 1` (so that `6m − 1 + l` is the length without truncation), the code is any subspace
with `K ≥ 2`, impure and nonadditive codes included, and `d` is any lower bound on its
distance. The clause for `l < 5` is `six_mul_add_four_le_card_of_distGE_even`; the clause for
`l = 5` (which holds for every `l`) is `six_mul_sub_one_le_card_of_distGE`. -/
theorem rains_theorem_fifteen (m l d : ℕ) (hm : 1 ≤ m) (hl : l ≤ 5)
    (hn : Fintype.card ι = 6 * m - 1 + l) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q d) :
    (l < 5 → d ≤ 2 * m + 1) ∧ (l = 5 → d ≤ 2 * m + 2) := by
  have h2 : d ≤ 2 * m + 2 := by
    by_contra h
    have := Q.six_mul_sub_one_le_card_of_distGE (m + 1) (by omega) hK
      (hd.mono (by omega))
    omega
  refine ⟨fun h5 => ?_, fun _ => h2⟩
  by_contra h
  have := Q.six_mul_add_four_le_card_of_distGE_even m hK (hd.mono (by omega))
  omega

end QCode
