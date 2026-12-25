/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsCert
import FTQCLean.Quantum.Code.RainsLift

/-!
# Rains' length bound `n ≥ 6t − 1` for every `t`

E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001), Theorem 15, odd distance: a qubit
code `((n, K, d))` with `K ≥ 2` and `d ≥ 2t + 1` has `n ≥ 6t − 1`, for every `t ≥ 1`, impure and
nonadditive codes included.

## Main statements

* `QCode.six_mul_sub_one_le_card_of_distGE`: `n ≥ 6t − 1`.
* `QCode.le_card_add_one_div_six_of_distGE`: `t ≤ ⌊(n + 1)/6⌋`, the last sentence of Theorem 15.

## The certificate

At length `N = 6t − 2` and distance `2t + 1`, with `c = 2^{2t−1}` and `x^{\underline k}` the
falling factorial, the bound weights are
`v_{2m} = c (2t − m) (3t−1−m)^{\underline{2t−1}}`,
`v_{2m+1} = c (6t−4−m) (3t−2−m)^{\underline{2t−1}}`,
and the shadow weights are
`u_{2m} = c (t − m) (3t−1−m)^{\underline{2t−1}}`, `u_{2m+1} = 3 c m (3t−2−m)^{\underline{2t−1}}`
(`RainsFinal.rv`, `RainsFinal.ru`); both vanish above `2t`. The proof has three steps.

* D1: the weights are the coefficients of a cubic times `(1 − X²)^{−(2t+1)}` (`v_coeff`,
  `u_coeff`).
* D2: their Krawtchouk sums are `2^{6t−4} (D₊(i) ± D₋(i))`, with
  `D₋(i) = (2i − 5t) ∏_{k=t+1}^{3t−1} (i − 2k)` and `D₊(i) = (2i − 15t + 8) ∏_{k=t}^{3t−2} (i−2k−1)`
  (`sum_rv`, `sum_ru`), by a substitution in the generating function (`coeff_lhs_eq`) and an
  integration by parts (`rhs_identity`).
* D3: the weights of the shadow program are `2^{6t−3}` times `D₋(i) − v_i` (even `i`) or
  `D₊(i) − v_i` (odd `i`), which are `0` or explicit nonnegative products (`weight_nonneg`), and
  positive at `i = 0` (`weight_zero_pos`).

The certificate at length `6t − 2` is transported to every length `n ≤ 6t − 2` by
`QCode.not_distGE_of_lift_le`.
-/

open Finset PowerSeries

namespace RainsFinal

/-! ### D1: the weights as coefficients -/

/-- The bound weights `v_j` (`2^{n−1}` times the paper weights). -/
def rv (t j : ℕ) : ℤ :=
  2 ^ (2 * t - 1) * if j % 2 = 0 then
      ((2 * t - j / 2 : ℕ) : ℤ) * (3 * t - 1 - j / 2).descFactorial (2 * t - 1)
    else ((6 * t - 4 - j / 2 : ℕ) : ℤ) * (3 * t - 2 - j / 2).descFactorial (2 * t - 1)

/-- The shadow weights `u_j`. -/
def ru (t j : ℕ) : ℤ :=
  2 ^ (2 * t - 1) * if j % 2 = 0 then
      ((t - j / 2 : ℕ) : ℤ) * (3 * t - 1 - j / 2).descFactorial (2 * t - 1)
    else 3 * ((j / 2 : ℕ) : ℤ) * (3 * t - 2 - j / 2).descFactorial (2 * t - 1)

/-- `E = (1 − X²)^{−(2t+1)}`. -/
noncomputable def E (t : ℕ) : ℚ⟦X⟧ := ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹

theorem coeff_E_even (t l : ℕ) : coeff (2 * l) (E t) = ((2 * t + l).choose (2 * t) : ℚ) := by
  rw [E, coeff_invOneSubSq, ite_eq_left (dvd_mul_right 2 l), Nat.mul_div_cancel_left l two_pos]

theorem coeff_E_odd (t l : ℕ) : coeff (2 * l + 1) (E t) = 0 := by
  rw [E, coeff_invOneSubSq, ite_eq_right (by omega)]

/-- The coefficients of a cubic times a power series. -/
theorem coeff_cubic_mul (p₀ p₁ p₂ p₃ : ℚ) (F : ℚ⟦X⟧) (r : ℕ) :
    coeff r ((C p₀ + C p₁ * X + C p₂ * X ^ 2 + C p₃ * X ^ 3) * F) =
      p₀ * coeff r F + (if 1 ≤ r then p₁ * coeff (r - 1) F else 0) +
        (if 2 ≤ r then p₂ * coeff (r - 2) F else 0) +
          (if 3 ≤ r then p₃ * coeff (r - 3) F else 0) := by
  simp only [add_mul, map_add, mul_assoc, coeff_C_mul]
  rw [show X * F = X ^ 1 * F by rw [pow_one], coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs <;> ring

/-- `A = C(a + l, a)`, `B = C(a + l, a + 1)`: Pascal and `(a + 1) B = l A`. -/
theorem choose_facts (a l : ℕ) :
    (a + 1 + l).choose (a + 1) = (a + l).choose a + (a + l).choose (a + 1) ∧
      (a + l).choose (a + 1) * (a + 1) = (a + l).choose a * l := by
  constructor
  · rw [show a + 1 + l = (a + l) + 1 by ring, Nat.choose_succ_succ]
  · rw [Nat.choose_succ_right_eq, show a + l - a = l by omega]

/-- The cubic `P_b = t + (5t − 3)X + tX² − (3t − 3)X³` of the bound weights. -/
noncomputable def Pb (t : ℕ) : ℚ⟦X⟧ :=
  C (t : ℚ) + C (5 * (t : ℚ) - 3) * X + C (t : ℚ) * X ^ 2 + C (3 - 3 * (t : ℚ)) * X ^ 3

/-- The cubic `P_u = 3(t − 1)X + 2tX² − 3(3t − 1)X³` of the shadow weights. -/
noncomputable def Pu (t : ℕ) : ℚ⟦X⟧ :=
  C 0 + C (3 * (t : ℚ) - 3) * X + C (2 * (t : ℚ)) * X ^ 2 + C (3 - 9 * (t : ℚ)) * X ^ 3

theorem rv_even (t l : ℕ) (hl : l ≤ t) :
    rv t (2 * (t - l)) = 2 ^ (2 * t - 1) * (((t + l : ℕ) : ℤ) *
      (2 * t - 1 + l).descFactorial (2 * t - 1)) := by
  unfold rv
  rw [ite_eq_left (by omega), show 2 * (t - l) / 2 = t - l by omega,
    show 2 * t - (t - l) = t + l by omega, show 3 * t - 1 - (t - l) = 2 * t - 1 + l by omega]

theorem rv_odd (t l : ℕ) (ht : 1 ≤ t) (hl : l + 1 ≤ t) :
    rv t (2 * (t - 1 - l) + 1) = 2 ^ (2 * t - 1) * (((5 * t - 3 + l : ℕ) : ℤ) *
      (2 * t - 1 + l).descFactorial (2 * t - 1)) := by
  unfold rv
  rw [ite_eq_right (by omega), show (2 * (t - 1 - l) + 1) / 2 = t - 1 - l by omega,
    show 6 * t - 4 - (t - 1 - l) = 5 * t - 3 + l by omega,
    show 3 * t - 2 - (t - 1 - l) = 2 * t - 1 + l by omega]

theorem ru_even (t l : ℕ) (hl : l ≤ t) :
    ru t (2 * (t - l)) =
      2 ^ (2 * t - 1) * ((l : ℤ) * (2 * t - 1 + l).descFactorial (2 * t - 1)) := by
  unfold ru
  rw [ite_eq_left (by omega), show 2 * (t - l) / 2 = t - l by omega, show t - (t - l) = l by omega,
    show 3 * t - 1 - (t - l) = 2 * t - 1 + l by omega]

theorem ru_odd (t l : ℕ) (ht : 1 ≤ t) (hl : l + 1 ≤ t) :
    ru t (2 * (t - 1 - l) + 1) = 2 ^ (2 * t - 1) * (3 * ((t - 1 - l : ℕ) : ℤ) *
      (2 * t - 1 + l).descFactorial (2 * t - 1)) := by
  unfold ru
  rw [ite_eq_right (by omega), show (2 * (t - 1 - l) + 1) / 2 = t - 1 - l by omega,
    show 3 * t - 2 - (t - 1 - l) = 2 * t - 1 + l by omega]

/-- The two binomial facts, cast to `ℚ`, with `a + 1 = 2t`. -/
theorem choose_facts_q (t l : ℕ) (ht : 1 ≤ t) :
    (((2 * t + l).choose (2 * t) : ℕ) : ℚ) =
        ((2 * t - 1 + l).choose (2 * t - 1) : ℕ) + ((2 * t - 1 + l).choose (2 * t) : ℕ) ∧
      (((2 * t - 1 + l).choose (2 * t) : ℕ) : ℚ) * (2 * t) =
        ((2 * t - 1 + l).choose (2 * t - 1) : ℕ) * l := by
  obtain ⟨h1, h2⟩ := choose_facts (2 * t - 1) l
  rw [show 2 * t - 1 + 1 = 2 * t by omega] at h1 h2
  constructor
  · rw [show 2 * t + l = 2 * t - 1 + 1 + l by omega, show 2 * t - 1 + 1 = 2 * t by omega, h1]
    push_cast; ring
  · have := congrArg (fun x : ℕ => (x : ℚ)) h2
    push_cast at this
    linarith

theorem desc_eq (t l : ℕ) : (((2 * t - 1 + l).descFactorial (2 * t - 1) : ℕ) : ℚ) =
    ((2 * t - 1).factorial : ℚ) * ((2 * t - 1 + l).choose (2 * t - 1) : ℕ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- **D1, bound weights, even index.** -/
theorem v_even_coeff (t l : ℕ) (ht : 1 ≤ t) (hl : l ≤ t) :
    (rv t (2 * (t - l)) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff (2 * l) (Pb t * E t) := by
  rw [rv_even t l hl]
  push_cast
  rw [desc_eq, Pb, coeff_cubic_mul]
  obtain ⟨hA, hB⟩ := choose_facts_q t l ht
  rcases l with _ | l
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), coeff_E_even]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one]
    ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * (l + 1) - 1 = 2 * l + 1 by omega,
      show 2 * (l + 1) - 2 = 2 * l by omega, coeff_E_odd, coeff_E_even, coeff_E_even]
    have h3 : (if 3 ≤ 2 * (l + 1) then (3 - 3 * (t : ℚ)) * coeff (2 * (l + 1) - 3) (E t) else 0) =
        0 := by
      split_ifs with h
      · rw [show 2 * (l + 1) - 3 = 2 * (l - 1) + 1 by omega, coeff_E_odd, mul_zero]
      · rfl
    rw [h3, show 2 * t + l = 2 * t - 1 + (l + 1) by omega, hA]
    push_cast at hB ⊢
    linear_combination (-(2 ^ (2 * t - 1) * ((2 * t - 1).factorial : ℚ))) * hB

theorem coeff_E_odd' (t r : ℕ) (h : r % 2 = 1) : coeff r (E t) = 0 := by
  rw [show r = 2 * (r / 2) + 1 by omega, coeff_E_odd]

/-- **D1, bound weights, odd index.** -/
theorem v_odd_coeff (t l : ℕ) (ht : 1 ≤ t) (hl : l + 1 ≤ t) :
    (rv t (2 * (t - 1 - l) + 1) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff (2 * l + 1) (Pb t * E t) := by
  rw [rv_odd t l ht hl]
  push_cast
  rw [desc_eq, Pb, coeff_cubic_mul, coeff_E_odd, Nat.cast_sub (by omega)]
  obtain ⟨hA, hB⟩ := choose_facts_q t l ht
  rcases l with _ | l
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 2 * 0 + 1 - 1 = 2 * 0 by omega, coeff_E_even]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_zero]
    push_cast; ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega,
      show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
      show 2 * (l + 1) + 1 - 3 = 2 * l by omega, coeff_E_odd, coeff_E_even, coeff_E_even,
      show 2 * t + l = 2 * t - 1 + (l + 1) by omega, hA]
    push_cast at hB ⊢
    linear_combination (-(2 ^ (2 * t - 1) * ((2 * t - 1).factorial : ℚ))) * hB

/-- **D1, shadow weights, even index.** -/
theorem u_even_coeff (t l : ℕ) (ht : 1 ≤ t) (hl : l ≤ t) :
    (ru t (2 * (t - l)) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff (2 * l) (Pu t * E t) := by
  rw [ru_even t l hl]
  push_cast
  rw [desc_eq, Pu, coeff_cubic_mul]
  obtain ⟨hA, hB⟩ := choose_facts_q t l ht
  rcases l with _ | l
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · have h3 : (if 3 ≤ 2 * (l + 1) then (3 - 9 * (t : ℚ)) * coeff (2 * (l + 1) - 3) (E t) else 0) =
        0 := by
      split_ifs with h
      · rw [coeff_E_odd' t _ (by omega), mul_zero]
      · rfl
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * (l + 1) - 1 = 2 * l + 1 by omega,
      show 2 * (l + 1) - 2 = 2 * l by omega, coeff_E_odd, coeff_E_even, coeff_E_even, h3,
      show 2 * t + l = 2 * t - 1 + (l + 1) by omega]
    push_cast at hB ⊢
    linear_combination (-(2 ^ (2 * t - 1) * ((2 * t - 1).factorial : ℚ))) * hB

/-- **D1, shadow weights, odd index.** -/
theorem u_odd_coeff (t l : ℕ) (ht : 1 ≤ t) (hl : l + 1 ≤ t) :
    (ru t (2 * (t - 1 - l) + 1) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff (2 * l + 1) (Pu t * E t) := by
  rw [ru_odd t l ht hl]
  push_cast
  rw [desc_eq, Pu, coeff_cubic_mul, coeff_E_odd, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  obtain ⟨hA, hB⟩ := choose_facts_q t l ht
  rcases l with _ | l
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 2 * 0 + 1 - 1 = 2 * 0 by omega, coeff_E_even]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_zero]
    push_cast; ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega,
      show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
      show 2 * (l + 1) + 1 - 3 = 2 * l by omega, coeff_E_odd, coeff_E_even, coeff_E_even,
      show 2 * t + l = 2 * t - 1 + (l + 1) by omega, hA]
    push_cast at hB ⊢
    linear_combination (3 * (2 ^ (2 * t - 1) * ((2 * t - 1).factorial : ℚ))) * hB

/-! ### D2: the Krawtchouk sums -/

/-- The bound weights as coefficients, every index `r ≤ 2t`. -/
theorem v_coeff (t r : ℕ) (ht : 1 ≤ t) (hr : r ≤ 2 * t) :
    (rv t (2 * t - r) : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff r (Pb t * E t) := by
  rcases Nat.even_or_odd' r with ⟨l, rfl | rfl⟩
  · rw [show 2 * t - 2 * l = 2 * (t - l) by omega]; exact v_even_coeff t l ht (by omega)
  · rw [show 2 * t - (2 * l + 1) = 2 * (t - 1 - l) + 1 by omega]
    exact v_odd_coeff t l ht (by omega)

/-- The shadow weights as coefficients, every index `r ≤ 2t`. -/
theorem u_coeff (t r : ℕ) (ht : 1 ≤ t) (hr : r ≤ 2 * t) :
    (ru t (2 * t - r) : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial * coeff r (Pu t * E t) := by
  rcases Nat.even_or_odd' r with ⟨l, rfl | rfl⟩
  · rw [show 2 * t - 2 * l = 2 * (t - l) by omega]; exact u_even_coeff t l ht (by omega)
  · rw [show 2 * t - (2 * l + 1) = 2 * (t - 1 - l) + 1 by omega]
    exact u_odd_coeff t l ht (by omega)

theorem rv_zero (t j : ℕ) (ht : 1 ≤ t) (hj : 2 * t < j) : rv t j = 0 := by
  unfold rv
  split_ifs with h
  all_goals rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

theorem ru_zero (t j : ℕ) (ht : 1 ≤ t) (hj : 2 * t < j) : ru t j = 0 := by
  unfold ru
  split_ifs with h
  all_goals rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

/-- The Krawtchouk polynomial as a rational power series coefficient. -/
theorem kgen_coeff_q (N i j : ℕ) : (((QCode.RainsGeneral.kgen N i).coeff j : ℤ) : ℚ) =
    coeff j ((1 + C (3 : ℚ) * X) ^ (N - i) * (1 - X) ^ i) := by
  have h : (((QCode.RainsGeneral.kgen N i).map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧) =
      (1 + C (3 : ℚ) * X) ^ (N - i) * (1 - X) ^ i := by
    simp only [QCode.RainsGeneral.kgen, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_sub]
    have h3 : ((Polynomial.map (Int.castRingHom ℚ) (Polynomial.C 3) : Polynomial ℚ) : ℚ⟦X⟧) =
        C 3 := by
      rw [Polynomial.map_C, Polynomial.coe_C]; simp
    rw [h3]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_map]; simp

/-- A weight sequence supported on `[0, 2t]` against the Krawtchouk polynomials. -/
theorem sum_weight_kgen (t N i : ℕ) (hN : 2 * t ≤ N) (w : ℕ → ℤ) (P : ℚ⟦X⟧)
    (hw0 : ∀ j, 2 * t < j → w j = 0)
    (hw : ∀ r, r ≤ 2 * t → (w (2 * t - r) : ℚ) = 2 ^ (2 * t - 1) * (2 * t - 1).factorial *
      coeff r (P * E t)) :
    ((∑ j ∈ range (N + 1), w j * (QCode.RainsGeneral.kgen N i).coeff j : ℤ) : ℚ) =
      2 ^ (2 * t - 1) * (2 * t - 1).factorial *
        coeff (2 * t) (P * E t * ((1 + C (3 : ℚ) * X) ^ (N - i) * (1 - X) ^ i)) := by
  rw [← sum_subset (range_subset_range.2 (by omega : 2 * t + 1 ≤ N + 1))
    (fun j _ hj => by rw [hw0 j (by simp at hj; omega), zero_mul]),
    ← sum_range_reflect, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (P * E t) * coeff b ((1 + C (3 : ℚ) * X) ^ (N - i) * (1 - X) ^ i)),
    mul_sum]
  push_cast
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ 2 * t := by simp at hr; omega
  rw [hw r hr', kgen_coeff_q]
  ring

/-- `D₋(x) = (2x − 5t) ∏_{k=t+1}^{3t−1} (x − 2k)`. -/
def Dm (t : ℕ) (x : ℤ) : ℤ := (2 * x - 5 * t) * ∏ k ∈ Ico (t + 1) (3 * t), (x - 2 * k)

/-- `D₊(x) = (2x − 15t + 8) ∏_{k=t}^{3t−2} (x − 2k − 1)`. -/
def Dp (t : ℕ) (x : ℤ) : ℤ := (2 * x - 15 * t + 8) * ∏ k ∈ Ico t (3 * t - 1), (x - 2 * k - 1)

/-- The common last step: the kernel identity at `a = i − 2t − 1` and the two products. -/
theorem kernel_step (t i : ℕ) (ht : 1 ≤ t) (ε : ℚ) (R : ℚ⟦X⟧)
    (hR : R * w2 ^ (2 * t + 1) = C 4 * (C (10 - 11 * t : ℚ) * (X * ((1 + X) * w2 ^ (2 * t))) +
      C (ε * (2 - t : ℚ)) * (X * w2 ^ (2 * t)) + C 2 * (C (2 * t + 1 : ℚ) * ((1 + X) *
        ((1 + X + C ε) * w2 ^ (2 * t))) -
          d⁄dX (X * ((1 + X) * ((1 + X + C ε) * w2 ^ (2 * t))))))) :
    2 ^ (2 * t - 1) * (2 * t - 1).factorial * (2 ^ (6 * t - 5) *
      coeff (2 * t) (R * binomialSeries ℚ ((i : ℚ) - 2 * t - 1) * w2 ^ (2 * t + 1))) =
    2 ^ (6 * t - 4) * ((Dp t i : ℚ) + ε * (Dm t i : ℚ)) := by
  rw [← rhs_identity t ht _ ε _ _ R hR, Dp, Dm]
  push_cast
  rw [prod_dp t ht, prod_dm t ht, show (i : ℚ) - 2 * t - 1 + 1 = i - 2 * t by ring,
    show (2 : ℚ) ^ (2 * t) = 2 ^ (2 * t - 1) * 2 by rw [← pow_succ]; congr 1; omega,
    show (2 : ℚ) ^ (6 * t - 4) = 2 ^ (6 * t - 5) * 2 by rw [← pow_succ]; congr 1; omega]
  ring

/-- **D2, bound weights:** `∑_j v_j K_j(i) = 2^{6t−4} (D₊(i) + D₋(i))`. -/
theorem sum_rv (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 2) :
    ∑ j ∈ range (6 * t - 2 + 1), rv t j * (QCode.RainsGeneral.kgen (6 * t - 2) i).coeff j =
      2 ^ (6 * t - 4) * (Dp t i + Dm t i) := by
  have h := sum_weight_kgen t (6 * t - 2) i (by omega) (rv t) (Pb t)
    (fun j hj => rv_zero t j ht hj) (fun r hr => v_coeff t r ht hr)
  rw [show Pb t * E t * ((1 + C (3 : ℚ) * X) ^ (6 * t - 2 - i) * (1 - X) ^ i) =
      (C (t : ℚ) + C (5 * (t : ℚ) - 3) * X + C (t : ℚ) * X ^ 2 + C (3 - 3 * (t : ℚ)) * X ^ 3) *
        ((1 - X ^ 2) ^ (2 * t + 1))⁻¹ * (1 + C 3 * X) ^ (6 * t - 2 - i) * (1 - X) ^ i by
      rw [Pb, E]; ring, coeff_lhs_eq t ht i hi] at h
  have hc : (C (t : ℚ) * d4 ^ 3 - C (5 * (t : ℚ) - 3) * X * d4 ^ 2 + C (t : ℚ) * X ^ 2 * d4 -
      C (3 - 3 * (t : ℚ)) * X ^ 3) = C (64 * t : ℚ) + C (64 * t + 48 : ℚ) * X +
        C (72 - 8 * t : ℚ) * X ^ 2 + C (24 - 12 * t : ℚ) * X ^ 3 := by
    simp only [d4, map_sub, map_add, map_mul, map_natCast, map_ofNat]; ring
  rw [hc, kernel_step t i ht 1 _ (hR_plus t ht), one_mul] at h
  exact_mod_cast h

/-- **D2, shadow weights:** `∑_j u_j K_j(i) = 2^{6t−4} (D₊(i) − D₋(i))`. -/
theorem sum_ru (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 2) :
    ∑ j ∈ range (6 * t - 2 + 1), ru t j * (QCode.RainsGeneral.kgen (6 * t - 2) i).coeff j =
      2 ^ (6 * t - 4) * (Dp t i - Dm t i) := by
  have h := sum_weight_kgen t (6 * t - 2) i (by omega) (ru t) (Pu t)
    (fun j hj => ru_zero t j ht hj) (fun r hr => u_coeff t r ht hr)
  rw [show Pu t * E t * ((1 + C (3 : ℚ) * X) ^ (6 * t - 2 - i) * (1 - X) ^ i) =
      (C 0 + C (3 * (t : ℚ) - 3) * X + C (2 * (t : ℚ)) * X ^ 2 + C (3 - 9 * (t : ℚ)) * X ^ 3) *
        ((1 - X ^ 2) ^ (2 * t + 1))⁻¹ * (1 + C 3 * X) ^ (6 * t - 2 - i) * (1 - X) ^ i by
      rw [Pu, E]; ring, coeff_lhs_eq t ht i hi] at h
  have hc : (C 0 * d4 ^ 3 - C (3 * (t : ℚ) - 3) * X * d4 ^ 2 + C (2 * (t : ℚ)) * X ^ 2 * d4 -
      C (3 - 9 * (t : ℚ)) * X ^ 3) = C (48 - 48 * t : ℚ) * X + C (72 - 64 * t : ℚ) * X ^ 2 +
        C (24 - 12 * t : ℚ) * X ^ 3 := by
    simp only [d4, map_sub, map_mul, map_natCast, map_ofNat, map_zero]; ring
  rw [hc, kernel_step t i ht (-1) _ (hR_minus t ht)] at h
  have h' : ((2 ^ (6 * t - 4) * (Dp t i - Dm t i) : ℤ) : ℚ) =
      2 ^ (6 * t - 4) * ((Dp t i : ℚ) + -1 * (Dm t i : ℚ)) := by push_cast; ring
  rw [← h'] at h
  exact_mod_cast h

/-! ### D3: the weights of the shadow program -/

/-- `∏_{k=a}^{a+L−1} (2m − 2k) = (−2)^L (a+L−1−m)^{\underline L}` for `m < a`. -/
theorem prod_two_sub (a L m : ℕ) (hm : m < a) :
    ∏ k ∈ Ico a (a + L), ((2 * m : ℤ) - 2 * k) =
      (-2) ^ L * ((a + L - 1 - m).descFactorial L : ℤ) := by
  rw [prod_Ico_eq_prod_range, show a + L - a = L by omega, ← prod_range_reflect,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show ((-2 : ℤ)) ^ L = ∏ _j ∈ range L, (-2 : ℤ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have e1 : ((a + L - 1 - m - j : ℕ) : ℤ) = a + L - 1 - m - j := by omega
  have e2 : ((a + (L - 1 - j) : ℕ) : ℤ) = a + L - 1 - j := by omega
  rw [e1, e2]; ring

/-- The weight of the shadow program, through `D₋` and `D₊`. -/
theorem weight_eq (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 2) :
    StabCode.shadowLPWeight (6 * t - 2) (6 * t - 2 - 1) (rv t) (ru t) i =
      2 ^ (6 * t - 3) * ((if i % 2 = 0 then Dm t i else Dp t i) - rv t i) := by
  rw [QCode.RainsGeneral.shadowLPWeight_eq_pair _ _ _ _ hi, QCode.RainsGeneral.pair,
    QCode.RainsGeneral.pair, sum_rv t i ht hi, sum_ru t i ht hi,
    show 6 * t - 2 - 1 = 6 * t - 3 by omega,
    show (2 : ℤ) ^ (6 * t - 3) = 2 ^ (6 * t - 4) * 2 by rw [← pow_succ]; congr 1; omega]
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, ite_eq_left (Nat.even_iff.1 h)]; ring
  · rw [h.neg_one_pow, ite_eq_right (Nat.odd_iff.1 h ▸ by norm_num)]; ring

/-- The even weights: `D₋(2m) − v_{2m} = 3 (t − m) 2^{2t−1} (3t−1−m)^{\underline{2t−1}}`,
`m ≤ t`. -/
theorem gap_even_le (t m : ℕ) (ht : 1 ≤ t) (hm : m ≤ t) :
    Dm t (2 * m : ℕ) - rv t (2 * m) =
      3 * ((t - m : ℕ) : ℤ) * (2 ^ (2 * t - 1) * (3 * t - 1 - m).descFactorial (2 * t - 1)) := by
  have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
  rw [Dm, show 3 * t = t + 1 + (2 * t - 1) by omega]
  push_cast
  rw [prod_two_sub (t + 1) (2 * t - 1) m (by omega), hodd.neg_pow,
    show t + 1 + (2 * t - 1) - 1 - m = 3 * t - 1 - m by omega]
  unfold rv
  rw [ite_eq_left (by omega), show 2 * m / 2 = m by omega, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)]
  push_cast; ring

theorem gap_even_gt (t m : ℕ) (ht : 1 ≤ t) (hm : t < m) (hm' : m < 3 * t) :
    Dm t (2 * m : ℕ) - rv t (2 * m) = 0 := by
  rw [Dm, prod_eq_zero (i := m) (mem_Ico.2 ⟨by omega, hm'⟩) (by push_cast; ring), mul_zero,
    zero_sub, neg_eq_zero]
  unfold rv
  rw [ite_eq_left (by omega), Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

/-- The odd weights: `D₊(2m+1) − v_{2m+1} = 3 (3t−2−m) 2^{2t−1} (3t−2−m)^{\underline{2t−1}}`,
`m < t`. -/
theorem gap_odd_lt (t m : ℕ) (ht : 1 ≤ t) (hm : m < t) :
    Dp t (2 * m + 1 : ℕ) - rv t (2 * m + 1) =
      3 * ((3 * t - 2 - m : ℕ) : ℤ) *
        (2 ^ (2 * t - 1) * (3 * t - 2 - m).descFactorial (2 * t - 1)) := by
  have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
  have e : ((3 * t - 2 - m : ℕ) : ℤ) = 3 * t - 2 - m := by omega
  rw [e]
  have hp : ∏ k ∈ Ico t (3 * t - 1), (((2 * m + 1 : ℕ) : ℤ) - 2 * k - 1) =
      ∏ k ∈ Ico t (t + (2 * t - 1)), ((2 * m : ℤ) - 2 * k) := by
    rw [show t + (2 * t - 1) = 3 * t - 1 by omega]
    exact prod_congr rfl fun k _ => by push_cast; ring
  rw [Dp, hp, prod_two_sub t (2 * t - 1) m hm, hodd.neg_pow,
    show t + (2 * t - 1) - 1 - m = 3 * t - 2 - m by omega]
  unfold rv
  rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)]
  push_cast; ring

theorem gap_odd_ge (t m : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) (hm' : m < 3 * t - 1) :
    Dp t (2 * m + 1 : ℕ) - rv t (2 * m + 1) = 0 := by
  rw [Dp, prod_eq_zero (i := m) (mem_Ico.2 ⟨hm, hm'⟩) (by push_cast; ring), mul_zero,
    zero_sub, neg_eq_zero]
  unfold rv
  rw [ite_eq_right (by omega), Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

/-- **D3:** every weight of the shadow program at length `6t − 2` is nonnegative. -/
theorem weight_nonneg (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 2) :
    0 ≤ StabCode.shadowLPWeight (6 * t - 2) (6 * t - 2 - 1) (rv t) (ru t) i := by
  rw [weight_eq t i ht hi]
  refine mul_nonneg (by positivity) ?_
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [ite_eq_left (by omega)]
    rcases le_or_gt m t with hm | hm
    · rw [gap_even_le t m ht hm]; positivity
    · rw [gap_even_gt t m ht hm (by omega)]
  · rw [ite_eq_right (by omega)]
    rcases lt_or_ge m t with hm | hm
    · rw [gap_odd_lt t m ht hm]; positivity
    · rw [gap_odd_ge t m ht hm (by omega)]

/-- **D3:** the weight at `0` is positive. -/
theorem weight_zero_pos (t : ℕ) (ht : 1 ≤ t) :
    0 < StabCode.shadowLPWeight (6 * t - 2) (6 * t - 2 - 1) (rv t) (ru t) 0 := by
  rw [weight_eq t 0 ht (by omega), ite_eq_left (by norm_num)]
  have h := gap_even_le t 0 ht (Nat.zero_le _)
  simp only [mul_zero, Nat.sub_zero, Nat.cast_zero] at h ⊢
  rw [h]
  have : 0 < (3 * t - 1).descFactorial (2 * t - 1) :=
    Nat.pos_of_ne_zero fun h0 => by have := Nat.descFactorial_eq_zero_iff_lt.1 h0; omega
  have : (0 : ℤ) < ((t : ℕ) : ℤ) := by exact_mod_cast ht
  positivity

theorem ru_nonneg (t j : ℕ) : 0 ≤ ru t j := by
  unfold ru; split_ifs <;> positivity

end RainsFinal

namespace QCode

open Module RainsFinal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **Rains' length bound for every qubit code, every `t ≥ 1`** (E. M. Rains, *Quantum shadow
enumerators*, quant-ph/9611001, Theorem 15, odd distance): a code with `K ≥ 2` and distance at
least `2t + 1` has at least `6t − 1` qubits. Impure and nonadditive codes are included.

Theorem 15 reads: "If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1
for l < 5, and d ≤ 2m + 2 for l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
((6m − 1, 1, 2m + 1)) (in particular, K = 2). In particular, any quantum code of length n can
correct at most ⌊(n+1)/6⌋ errors." This theorem is the last sentence for `K > 1`, equivalently
`d ≤ 2m + 2` for every `l`. The clause `d ≤ 2m + 1` for `l < 5` (the even distances `2m + 2`)
is `QCode.six_mul_add_four_le_card_of_distGE_even`, and the whole first sentence is
`QCode.rains_theorem_fifteen`. The "Moreover" part is not proved here.

The proof is one certificate of the shadow linear program at length `6t − 2` for every `t`, with
closed-form weights (`RainsFinal.rv`, `RainsFinal.ru`), transported to every shorter length by
`QCode.not_distGE_of_lift_le`. -/
theorem six_mul_sub_one_le_card_of_distGE (t : ℕ) (ht : 1 ≤ t) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) : 6 * t - 1 ≤ Fintype.card ι := by
  by_contra hlt
  have hcard : 0 < Fintype.card ι := by
    by_contra h0
    have := Q.finrank_le_one_of_card_eq_zero (by omega)
    omega
  refine Q.not_distGE_of_lift_le (N := 6 * t - 2) (rv t) (ru t) (fun j _ hj => ?_)
    (fun j _ => ru_nonneg t j) (weight_zero_pos t ht)
    (fun i hi _ => weight_nonneg t i ht (by have := mem_range.1 hi; omega)) (by omega) hcard hK hd
  rw [rv_zero t j ht (by omega)]

/-- **Rains, quant-ph/9611001, Theorem 15, last sentence, for `K > 1`:** a qubit code of length
`n` with `K ≥ 2` that corrects `t` errors (distance at least `2t + 1`) has `t ≤ ⌊(n + 1)/6⌋`. -/
theorem le_card_add_one_div_six_of_distGE (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) : t ≤ (Fintype.card ι + 1) / 6 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  have := Q.six_mul_sub_one_le_card_of_distGE t ht hK hd
  omega

end QCode
