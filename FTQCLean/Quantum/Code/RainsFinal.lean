/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsCert
import FTQCLean.Quantum.Code.RainsLift

/-!
# DRAFT Rains final
-/

open Finset PowerSeries

namespace RainsFinal

/-! ### D1: the weights as coefficients -/

/-- The bound weights `v_j` (`2^{n−1}` times the paper weights). -/
def rv (t j : ℕ) : ℤ :=
  2 ^ (2 * t - 1) * if j % 2 = 0 then ((2 * t - j / 2 : ℕ) : ℤ) * (3 * t - 1 - j / 2).descFactorial (2 * t - 1)
    else ((6 * t - 4 - j / 2 : ℕ) : ℤ) * (3 * t - 2 - j / 2).descFactorial (2 * t - 1)

/-- The shadow weights `u_j`. -/
def ru (t j : ℕ) : ℤ :=
  2 ^ (2 * t - 1) * if j % 2 = 0 then ((t - j / 2 : ℕ) : ℤ) * (3 * t - 1 - j / 2).descFactorial (2 * t - 1)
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
        (if 2 ≤ r then p₂ * coeff (r - 2) F else 0) + (if 3 ≤ r then p₃ * coeff (r - 3) F else 0) := by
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
    ru t (2 * (t - l)) = 2 ^ (2 * t - 1) * ((l : ℤ) * (2 * t - 1 + l).descFactorial (2 * t - 1)) := by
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
    have h3 : (if 3 ≤ 2 * (l + 1) then (3 - 3 * (t : ℚ)) * coeff (2 * (l + 1) - 3) (E t) else 0) = 0 := by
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
      show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega, show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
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
      show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega, show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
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
    simp [QCode.RainsGeneral.kgen, map_ofNat]
    left; congr 2; rw [show (3 : ℚ⟦X⟧) = C 3 from (map_ofNat C 3).symm]; congr 1
    rw [← Polynomial.C_ofNat, Polynomial.coe_C]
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

end RainsFinal
