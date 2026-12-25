/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsK3LHS
import FTQCLean.Quantum.Code.RainsFinal
import FTQCLean.Quantum.Code.RainsEvenFinal
import FTQCLean.Quantum.Code.RainsMoreover

/-!
# DRAFT Rains Moreover every t
-/

open Finset PowerSeries

namespace RainsK3

/-! ### The weights -/

/-- The bound weights, read backwards: the coefficients of
`(15 + 18X + 20X² + 46X³ + 29X⁴)(1 − X²)^{−2t−2}`. -/
def pv (t r : ℕ) : ℕ :=
  if r % 2 = 0 then 15 * (2 * t + 1 + r / 2).choose (2 * t + 1) +
      20 * (2 * t + r / 2).choose (2 * t + 1) + 29 * (2 * t + r / 2 - 1).choose (2 * t + 1)
  else 18 * (2 * t + 1 + r / 2).choose (2 * t + 1) + 46 * (2 * t + r / 2).choose (2 * t + 1)

/-- The shadow weights, read backwards: the coefficients of `(7X + 9X³ + 16X⁴)(1 − X²)^{−2t−2}`. -/
def pu (t r : ℕ) : ℕ :=
  if r % 2 = 0 then 16 * (2 * t + r / 2 - 1).choose (2 * t + 1)
  else 7 * (2 * t + 1 + r / 2).choose (2 * t + 1) + 9 * (2 * t + r / 2).choose (2 * t + 1)

/-- The bound weights of the certificate at length `6t − 1`. -/
def wB (t j : ℕ) : ℤ := if j ≤ 2 * t then (pv t (2 * t - j) : ℤ) else 0

/-- The shadow weights of the certificate at length `6t − 1`. -/
def wS (t j : ℕ) : ℤ := if j ≤ 2 * t then 4 * (pu t (2 * t - j) : ℤ) else 0

/-- `E = (1 − X²)^{−(2t+2)}`. -/
noncomputable def E (t : ℕ) : ℚ⟦X⟧ := ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 2))⁻¹

theorem coeff_E_even (t l : ℕ) : coeff (2 * l) (E t) = ((2 * t + 1 + l).choose (2 * t + 1) : ℚ) := by
  rw [E, show 2 * t + 2 = (2 * t + 1) + 1 by ring, RainsEven.coeff_inv_one_sub_X_sq_pow,
    ite_eq_left (dvd_mul_right 2 l), Nat.mul_div_cancel_left l two_pos]

theorem coeff_E_odd (t r : ℕ) (h : r % 2 = 1) : coeff r (E t) = 0 := by
  rw [E, show 2 * t + 2 = (2 * t + 1) + 1 by ring, RainsEven.coeff_inv_one_sub_X_sq_pow,
    ite_eq_right (by omega)]

/-- The coefficients of a quartic times a power series. -/
theorem coeff_quartic_mul (p₀ p₁ p₂ p₃ p₄ : ℚ) (F : ℚ⟦X⟧) (r : ℕ) :
    coeff r ((C p₀ + C p₁ * X + C p₂ * X ^ 2 + C p₃ * X ^ 3 + C p₄ * X ^ 4) * F) =
      p₀ * coeff r F + (if 1 ≤ r then p₁ * coeff (r - 1) F else 0) +
        (if 2 ≤ r then p₂ * coeff (r - 2) F else 0) +
        (if 3 ≤ r then p₃ * coeff (r - 3) F else 0) +
        (if 4 ≤ r then p₄ * coeff (r - 4) F else 0) := by
  simp only [add_mul, map_add, mul_assoc, coeff_C_mul]
  rw [show X * F = X ^ 1 * F by rw [pow_one], coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul',
    coeff_X_pow_mul']
  split_ifs <;> ring

/-- The quartic of the bound weights. -/
noncomputable def Pv : ℚ⟦X⟧ := C 15 + C 18 * X + C 20 * X ^ 2 + C 46 * X ^ 3 + C 29 * X ^ 4

/-- The quartic of the shadow weights. -/
noncomputable def Pu : ℚ⟦X⟧ := C 0 + C 7 * X + C 0 * X ^ 2 + C 9 * X ^ 3 + C 16 * X ^ 4

theorem choose_zero_small (t l : ℕ) (hl : l < 2) : (2 * t + l - 1).choose (2 * t + 1) = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

theorem coeff_E_odd' (t l : ℕ) : coeff (2 * l + 1) (E t) = 0 := coeff_E_odd t _ (by omega)

theorem pv_coeff (t r : ℕ) : (pv t r : ℚ) = coeff r (Pv * E t) := by
  rw [Pv, coeff_quartic_mul]
  rcases Nat.even_or_odd' r with ⟨l, rfl | rfl⟩
  · rw [pv, ite_eq_left (by omega), show 2 * l / 2 = l by omega, coeff_E_even]
    rcases l with _ | _ | l
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (n := 2 * t + 0) (by omega),
        Nat.choose_eq_zero_of_lt (n := 2 * t + 0 - 1) (by omega)]
      push_cast; ring
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show 2 * (0 + 1) - 1 = 2 * 0 + 1 by omega,
        show 2 * (0 + 1) - 2 = 2 * 0 by omega, coeff_E_odd', coeff_E_even,
        Nat.choose_eq_zero_of_lt (n := 2 * t + (0 + 1) - 1) (by omega)]
      push_cast; ring_nf
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), show 2 * (l + 1 + 1) - 1 = 2 * (l + 1) + 1 by omega,
        show 2 * (l + 1 + 1) - 2 = 2 * (l + 1) by omega,
        show 2 * (l + 1 + 1) - 3 = 2 * l + 1 by omega,
        show 2 * (l + 1 + 1) - 4 = 2 * l by omega]
      simp only [coeff_E_odd', coeff_E_even]
      rw [show 2 * t + 1 + (l + 1) = 2 * t + (l + 1 + 1) by omega,
        show 2 * t + 1 + l = 2 * t + (l + 1 + 1) - 1 by omega]
      push_cast; ring
  · rw [pv, ite_eq_right (by omega), show (2 * l + 1) / 2 = l by omega, coeff_E_odd']
    rcases l with _ | l
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show 2 * 0 + 1 - 1 = 2 * 0 by omega, coeff_E_even,
        Nat.choose_eq_zero_of_lt (n := 2 * t + 0) (by omega)]
      push_cast; ring
    · have h4 : (if 4 ≤ 2 * (l + 1) + 1 then (29 : ℚ) * coeff (2 * (l + 1) + 1 - 4) (E t)
          else 0) = 0 := by
        split_ifs
        · rw [show 2 * (l + 1) + 1 - 4 = 2 * (l - 1) + 1 by omega, coeff_E_odd', mul_zero]
        · rfl
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), h4,
        show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega,
        show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
        show 2 * (l + 1) + 1 - 3 = 2 * l by omega]
      simp only [coeff_E_odd', coeff_E_even]
      rw [show 2 * t + 1 + l = 2 * t + (l + 1) by omega]
      push_cast; ring

theorem pu_coeff (t r : ℕ) : (pu t r : ℚ) = coeff r (Pu * E t) := by
  rw [Pu, coeff_quartic_mul]
  rcases Nat.even_or_odd' r with ⟨l, rfl | rfl⟩
  · rw [pu, ite_eq_left (by omega), show 2 * l / 2 = l by omega]
    rcases l with _ | _ | l
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (n := 2 * t + 0 - 1) (by omega)]
      push_cast; ring
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show 2 * (0 + 1) - 1 = 2 * 0 + 1 by omega, coeff_E_odd',
        Nat.choose_eq_zero_of_lt (n := 2 * t + (0 + 1) - 1) (by omega)]
      push_cast; ring
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), show 2 * (l + 1 + 1) - 1 = 2 * (l + 1) + 1 by omega,
        show 2 * (l + 1 + 1) - 3 = 2 * l + 1 by omega,
        show 2 * (l + 1 + 1) - 4 = 2 * l by omega]
      simp only [coeff_E_odd', coeff_E_even]
      rw [show 2 * t + 1 + l = 2 * t + (l + 1 + 1) - 1 by omega]
      push_cast; ring
  · rw [pu, ite_eq_right (by omega), show (2 * l + 1) / 2 = l by omega, coeff_E_odd']
    rcases l with _ | l
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show 2 * 0 + 1 - 1 = 2 * 0 by omega, coeff_E_even,
        Nat.choose_eq_zero_of_lt (n := 2 * t + 0) (by omega)]
      push_cast; ring
    · have h4 : (if 4 ≤ 2 * (l + 1) + 1 then (16 : ℚ) * coeff (2 * (l + 1) + 1 - 4) (E t)
          else 0) = 0 := by
        split_ifs
        · rw [show 2 * (l + 1) + 1 - 4 = 2 * (l - 1) + 1 by omega, coeff_E_odd', mul_zero]
        · rfl
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), h4,
        show 2 * (l + 1) + 1 - 1 = 2 * (l + 1) by omega,
        show 2 * (l + 1) + 1 - 2 = 2 * l + 1 by omega,
        show 2 * (l + 1) + 1 - 3 = 2 * l by omega]
      simp only [coeff_E_odd', coeff_E_even]
      rw [show 2 * t + 1 + l = 2 * t + (l + 1) by omega]
      push_cast; ring

/-! ### The weights in closed form -/

theorem choose_a (s l : ℕ) : (s + 1) * (s + 2) * (s + 2 + l).choose (s + 2) =
    (s + l).choose s * (s + 1 + l) * (s + 2 + l) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s)
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (s + 2 + l) (s + 2)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (s + l) s
  have h3 : (s + 2 + l).descFactorial (s + 2) = (s + 2 + l) * ((s + 1 + l) *
      (s + l).descFactorial s) := by
    rw [show s + 2 + l = (s + l + 1) + 1 by ring, show s + 2 = s + 1 + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]; ring
  calc s.factorial * ((s + 1) * (s + 2) * (s + 2 + l).choose (s + 2))
      = (s + 2).factorial * (s + 2 + l).choose (s + 2) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    _ = _ := by rw [← h1, h3, h2]; ring

theorem choose_b (s l : ℕ) : (s + 1) * (s + 2) * (s + 1 + l).choose (s + 2) =
    (s + l).choose s * l * (s + 1 + l) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s)
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (s + 1 + l) (s + 2)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (s + l) s
  have h3 : (s + 1 + l).descFactorial (s + 2) = (s + 1 + l) * (l * (s + l).descFactorial s) := by
    rw [show s + 1 + l = (s + l) + 1 by ring, show s + 2 = s + 1 + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ, show s + l - s = l by omega]
  calc s.factorial * ((s + 1) * (s + 2) * (s + 1 + l).choose (s + 2))
      = (s + 2).factorial * (s + 1 + l).choose (s + 2) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    _ = _ := by rw [← h1, h3, h2]; ring

theorem choose_c (s l : ℕ) : (s + 1) * (s + 2) * (s + l).choose (s + 2) =
    (s + l).choose s * l * (l - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s)
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (s + l) (s + 2)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (s + l) s
  have h3 : (s + l).descFactorial (s + 2) = (l - 1) * (l * (s + l).descFactorial s) := by
    rw [show s + 2 = s + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
      show s + l - (s + 1) = l - 1 by omega, show s + l - s = l by omega]
  calc s.factorial * ((s + 1) * (s + 2) * (s + l).choose (s + 2))
      = (s + 2).factorial * (s + l).choose (s + 2) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    _ = _ := by rw [← h1, h3, h2]; ring

/-- `G(l) = C(2t − 1 + l, 2t − 1)`. -/
def G (t l : ℕ) : ℕ := (2 * t - 1 + l).choose (2 * t - 1)

/-- The even bound weights: `2t(2t+1) pv(2l) = G(l)(15(2t+l)(2t+1+l) + 20l(2t+l) + 29l(l−1))`. -/
theorem pv_even (t l : ℕ) (ht : 1 ≤ t) :
    2 * (t : ℚ) * (2 * t + 1) * (pv t (2 * l) : ℚ) = (G t l : ℚ) * (15 * (2 * t + l) *
      (2 * t + 1 + l) + 20 * l * (2 * t + l) + 29 * l * (l - 1)) := by
  have ha := choose_a (2 * t - 1) l
  have hb := choose_b (2 * t - 1) l
  have hc := choose_c (2 * t - 1) l
  rw [show 2 * t - 1 + 1 = 2 * t by omega, show 2 * t - 1 + 2 = 2 * t + 1 by omega] at ha hb hc
  rw [pv, ite_eq_left (by omega), show 2 * l / 2 = l by omega, G,
    show 2 * t + l - 1 = 2 * t - 1 + l by omega]
  have ha' := congrArg (fun x : ℕ => (x : ℚ)) ha
  have hb' := congrArg (fun x : ℕ => (x : ℚ)) hb
  have hc' := congrArg (fun x : ℕ => (x : ℚ)) hc
  have hl : ((l - 1 : ℕ) : ℚ) * l = ((l : ℚ) - 1) * l := by
    rcases l with _ | l
    · simp
    · push_cast; ring
  push_cast at ha' hb' hc' ⊢
  linear_combination 15 * ha' + 20 * hb' + 29 * hc' +
    29 * ((2 * t - 1 + l).choose (2 * t - 1) : ℚ) * hl

/-- The odd bound weights: `2t(2t+1) pv(2l+1) = G(l+1)(l+1)(18(2t+1+l) + 46l)`. -/
theorem pv_odd (t l : ℕ) (ht : 1 ≤ t) :
    2 * (t : ℚ) * (2 * t + 1) * (pv t (2 * l + 1) : ℚ) =
      (G t (l + 1) : ℚ) * (l + 1) * (18 * (2 * t + 1 + l) + 46 * l) := by
  have hb := choose_b (2 * t - 1) (l + 1)
  have hc := choose_c (2 * t - 1) (l + 1)
  rw [show 2 * t - 1 + 1 = 2 * t by omega, show 2 * t - 1 + 2 = 2 * t + 1 by omega] at hb hc
  rw [show 2 * t + (l + 1) = 2 * t + 1 + l by omega,
    show 2 * t - 1 + (l + 1) = 2 * t + l by omega] at hb
  rw [show 2 * t - 1 + (l + 1) = 2 * t + l by omega, show l + 1 - 1 = l by omega] at hc
  rw [pv, ite_eq_right (by omega), show (2 * l + 1) / 2 = l by omega, G,
    show 2 * t - 1 + (l + 1) = 2 * t + l by omega]
  have hb' := congrArg (fun x : ℕ => (x : ℚ)) hb
  have hc' := congrArg (fun x : ℕ => (x : ℚ)) hc
  push_cast at hb' hc' ⊢
  linear_combination 18 * hb' + 46 * hc'

/-! ### D2: the Krawtchouk sums -/

/-- `∏_{k=t+1}^{3t−1} (x − 2k)`. -/
def Pe (t : ℕ) (x : ℚ) : ℚ := ∏ k ∈ Ico (t + 1) (3 * t), (x - 2 * k)

/-- `∏_{k=t+1}^{3t−1} (x − 2k − 1)`. -/
def Po (t : ℕ) (x : ℚ) : ℚ := ∏ k ∈ Ico (t + 1) (3 * t), (x - 2 * k - 1)

/-- `D₋(x) = (2x − 16t/3) ∏_{k=t+1}^{3t−1} (x − 2k)`. -/
def Dm (t : ℕ) (x : ℚ) : ℚ := (2 * x - 16 * t / 3) * Pe t x

/-- `D₊(x) = (2x − (76t + 30)/15) ∏_{k=t+1}^{3t−1} (x − 2k − 1)`. -/
def Dp (t : ℕ) (x : ℚ) : ℚ := (2 * x - (76 * t + 30) / 15) * Po t x

theorem w2_pow_succ (t : ℕ) : w2 ^ (2 * t + 1) = (C 2 + X) * w2 ^ (2 * t + 2) := by
  rw [show 2 * t + 2 = (2 * t + 1) + 1 by ring, pow_succ w2 (2 * t + 1),
    mul_comm (w2 ^ (2 * t + 1)) w2, ← mul_assoc, w2_mul, one_mul]

/-- The two integration-by-parts terms. -/
noncomputable def I₁ (t : ℕ) : ℚ⟦X⟧ := C (2 * t + 1 : ℚ) * ((1 + X) * ((1 + X) * w2 ^ (2 * t))) -
  d⁄dX (X * ((1 + X) * ((1 + X) * w2 ^ (2 * t))))

noncomputable def I₂ (t : ℕ) : ℚ⟦X⟧ := C (2 * t + 1 : ℚ) * ((1 + X) * w2 ^ (2 * t)) -
  d⁄dX (X * ((1 + X) * w2 ^ (2 * t)))

/-- The bound identity: `t R_v (2+X)^{−2t−2} = 8 (30 I₁ + 30 I₂ + (60 − 20t) X(1+X)W + (30 − 16t) XW)`. -/
theorem hv (t : ℕ) (ht : 1 ≤ t) :
    C (t : ℚ) * ((C 15 * d4 ^ 4 - C 18 * X * d4 ^ 3 + C 20 * X ^ 2 * d4 ^ 2 - C 46 * X ^ 3 * d4 +
      C 29 * X ^ 4) * w2 ^ (2 * t + 2)) = C 8 * (C 30 * I₁ t + C 30 * I₂ t +
        C (60 - 20 * t : ℚ) * (X * ((1 + X) * w2 ^ (2 * t))) +
          C (30 - 16 * t : ℚ) * (X * w2 ^ (2 * t))) := by
  simp only [I₁, I₂, Derivation.leibniz, map_add, derivative_X, smul_eq_mul,
    Derivation.map_one_eq_zero, derivative_w2_pow t ht, d4]
  rw [w2_pow_eq t, w2_pow_succ t]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
  ring

/-- The shadow identity: `t R_u (2+X)^{−2t−2} = 2 (30 I₂ + (30 − 16t) XW − 30 I₁ − (60 − 20t) X(1+X)W)`. -/
theorem hu (t : ℕ) (ht : 1 ≤ t) :
    C (t : ℚ) * ((C 0 * d4 ^ 4 - C 7 * X * d4 ^ 3 + C 0 * X ^ 2 * d4 ^ 2 - C 9 * X ^ 3 * d4 +
      C 16 * X ^ 4) * w2 ^ (2 * t + 2)) = C 2 * (C 30 * I₂ t +
        C (30 - 16 * t : ℚ) * (X * w2 ^ (2 * t)) + C (-30) * I₁ t +
          C (20 * t - 60 : ℚ) * (X * ((1 + X) * w2 ^ (2 * t)))) := by
  simp only [I₁, I₂, Derivation.leibniz, map_add, derivative_X, smul_eq_mul,
    Derivation.map_one_eq_zero, derivative_w2_pow t ht, d4]
  rw [w2_pow_eq t, w2_pow_succ t]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one, map_zero, map_neg]
  ring

theorem coeff_X_mul_pred (t : ℕ) (ht : 1 ≤ t) (Y : ℚ⟦X⟧) :
    coeff (2 * t - 1) Y = coeff (2 * t) (X * Y) := by
  rw [show 2 * t = 2 * t - 1 + 1 by omega, coeff_succ_X_mul, Nat.add_sub_cancel]

/-- The two products as coefficients, at `α = x − 2t − 2`. -/
theorem Pe_eq (t : ℕ) (ht : 1 ≤ t) (x : ℚ) : Pe t x = 2 ^ (2 * t) * (2 * t - 1).factorial *
    coeff (2 * t) (binomialSeries ℚ (x - 2 * t - 2) * (X * ((1 + X) * w2 ^ (2 * t)))) := by
  rw [Pe, prod_dm t ht x, show x - 2 * t - 1 = (x - 2 * t - 2) + 1 by ring,
    RainsEven.binomialSeries_succ, coeff_X_mul_pred t ht]
  congr 2; ring

theorem Po_eq (t : ℕ) (ht : 1 ≤ t) (x : ℚ) : Po t x = 2 ^ (2 * t) * (2 * t - 1).factorial *
    coeff (2 * t) (binomialSeries ℚ (x - 2 * t - 2) * (X * w2 ^ (2 * t))) := by
  have h := prod_dm t ht (x - 1)
  rw [show x - 1 - 2 * t - 1 = x - 2 * t - 2 by ring, coeff_X_mul_pred t ht] at h
  rw [Po, show binomialSeries ℚ (x - 2 * t - 2) * (X * w2 ^ (2 * t)) =
    X * (binomialSeries ℚ (x - 2 * t - 2) * w2 ^ (2 * t)) by ring, ← h]
  exact prod_congr rfl fun _ _ => by ring

open QCode.RainsGeneral in
/-- **D2, bound weights.** -/
theorem pair_wB (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 1) :
    (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
      (pair (6 * t - 1) (wB t) (kgen (6 * t - 1) i) : ℚ) =
      2 ^ (6 * t - 6) * 120 * (Dm t i + Dp t i) := by
  rw [RainsEven.pair_eq_coeff (M := 2 * t) (by omega) (wB t) 1 (Pv * E t) _ _
    (fun j => RainsEven.coeff_kser _ _ j) (fun j hj => by rw [wB, ite_eq_right (by omega)])
    (fun j hj => by rw [wB, ite_eq_left hj, one_mul, ← pv_coeff]; push_cast; rfl), one_mul,
    show Pv * E t * ((1 + C (3 : ℚ) * X) ^ (6 * t - 1 - i) * (1 - X) ^ i) =
      (C 15 + C 18 * X + C 20 * X ^ 2 + C 46 * X ^ 3 + C 29 * X ^ 4) *
        ((1 - X ^ 2) ^ (2 * t + 2))⁻¹ * (1 + C 3 * X) ^ (6 * t - 1 - i) * (1 - X) ^ i by
      rw [Pv, E]; ring, coeff_lhs_k3 t ht i hi]
  set B := binomialSeries ℚ ((i : ℚ) - 2 * t - 2)
  set W := w2 ^ (2 * t)
  have hk := congrArg (fun F => coeff (2 * t) (B * F)) (hv t ht)
  rw [show B * (C (t : ℚ) * ((C 15 * d4 ^ 4 - C 18 * X * d4 ^ 3 + C 20 * X ^ 2 * d4 ^ 2 -
      C 46 * X ^ 3 * d4 + C 29 * X ^ 4) * w2 ^ (2 * t + 2))) = C (t : ℚ) *
      ((C 15 * d4 ^ 4 - C 18 * X * d4 ^ 3 + C 20 * X ^ 2 * d4 ^ 2 - C 46 * X ^ 3 * d4 +
        C 29 * X ^ 4) * B * w2 ^ (2 * t + 2)) by ring,
    show B * (C 8 * (C 30 * I₁ t + C 30 * I₂ t + C (60 - 20 * t : ℚ) * (X * ((1 + X) * W)) +
      C (30 - 16 * t : ℚ) * (X * W))) = C 8 * (C 30 * (B * I₁ t) + C 30 * (B * I₂ t) +
        C (60 - 20 * t : ℚ) * (B * (X * ((1 + X) * W))) + C (30 - 16 * t : ℚ) * (B * (X * W)))
      by ring] at hk
  simp only [coeff_C_mul, map_add] at hk
  rw [I₁, ← coeff_mul_a, I₂, ← coeff_mul_a] at hk
  rw [Dm, Dp, Pe_eq t ht, Po_eq t ht]
  linear_combination (2 ^ (6 * t - 6) * 2 ^ (2 * t) * ((2 * t - 1).factorial : ℚ)) * hk

open QCode.RainsGeneral in
/-- **D2, shadow weights.** -/
theorem pair_wS (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 1) :
    (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
      (pair (6 * t - 1) (wS t) (kgen (6 * t - 1) i) : ℚ) =
      2 ^ (6 * t - 6) * 120 * (Dp t i - Dm t i) := by
  rw [RainsEven.pair_eq_coeff (M := 2 * t) (by omega) (wS t) 4 (Pu * E t) _ _
    (fun j => RainsEven.coeff_kser _ _ j) (fun j hj => by rw [wS, ite_eq_right (by omega)])
    (fun j hj => by rw [wS, ite_eq_left hj, ← pu_coeff]; push_cast; rfl),
    show Pu * E t * ((1 + C (3 : ℚ) * X) ^ (6 * t - 1 - i) * (1 - X) ^ i) =
      (C 0 + C 7 * X + C 0 * X ^ 2 + C 9 * X ^ 3 + C 16 * X ^ 4) *
        ((1 - X ^ 2) ^ (2 * t + 2))⁻¹ * (1 + C 3 * X) ^ (6 * t - 1 - i) * (1 - X) ^ i by
      rw [Pu, E]; ring, coeff_lhs_k3 t ht i hi]
  set B := binomialSeries ℚ ((i : ℚ) - 2 * t - 2)
  set W := w2 ^ (2 * t)
  have hk := congrArg (fun F => coeff (2 * t) (B * F)) (hu t ht)
  rw [show B * (C (t : ℚ) * ((C 0 * d4 ^ 4 - C 7 * X * d4 ^ 3 + C 0 * X ^ 2 * d4 ^ 2 -
      C 9 * X ^ 3 * d4 + C 16 * X ^ 4) * w2 ^ (2 * t + 2))) = C (t : ℚ) *
      ((C 0 * d4 ^ 4 - C 7 * X * d4 ^ 3 + C 0 * X ^ 2 * d4 ^ 2 - C 9 * X ^ 3 * d4 +
        C 16 * X ^ 4) * B * w2 ^ (2 * t + 2)) by ring,
    show B * (C 2 * (C 30 * I₂ t + C (30 - 16 * t : ℚ) * (X * W) + C (-30) * I₁ t +
      C (20 * t - 60 : ℚ) * (X * ((1 + X) * W)))) = C 2 * (C 30 * (B * I₂ t) +
        C (30 - 16 * t : ℚ) * (B * (X * W)) + C (-30) * (B * I₁ t) +
          C (20 * t - 60 : ℚ) * (B * (X * ((1 + X) * W)))) by ring] at hk
  simp only [coeff_C_mul, map_add] at hk
  rw [I₁, ← coeff_mul_a, I₂, ← coeff_mul_a] at hk
  rw [Dm, Dp, Pe_eq t ht, Po_eq t ht]
  linear_combination (4 * 2 ^ (6 * t - 6) * 2 ^ (2 * t) * ((2 * t - 1).factorial : ℚ)) * hk

end RainsK3
