/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.K3LHS
import FTQCLean.Quantum.Code.Rains.Final
import FTQCLean.Quantum.Code.Rains.EvenFinal
import FTQCLean.Quantum.Code.Rains.Moreover

/-!
# Rains' "Moreover" for every `t`: no `((6t − 1, K ≥ 3, 2t + 1))` qubit code

E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001, v2), Theorem 15, verbatim:

> If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 if l < 5, and
> d ≤ 2m + 2 if l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
> ((6m − 1, 1, 2m + 1)) (in particular, K = 2).

`QCode.not_distGE_of_card_eq_six_mul_sub_one` proves the count in the "Moreover" sentence for every
`t = m ≥ 1`. No `((6t − 1, K, 2t + 1))` code with `K ≥ 3` exists, impure and nonadditive codes
included. The structural statement (the code is the even subcode of a `((6m − 1, 1, 2m + 1))`
code) is not proved.

## The certificate

The proof is `docs/research/rains/rains_moreover_every_t.md`. The certificate of the shadow linear
program for `K = 3` (`QCode.not_distGE_of_shadowLPK`) is the family of
`docs/research/rains/rains_thm15_proof.md` §10 (`a = 16t/3`, `b = (76t + 30)/15`). Its weights, read
backwards, are the coefficients of `(15 + 18X + 20X² + 46X³ + 29X⁴)(1 − X²)^{−2t−2}` (bound,
`RainsK3.wB`) and of `4(7X + 9X³ + 16X⁴)(1 − X²)^{−2t−2}` (shadow, `RainsK3.wS`).

* D1, `pv_coeff`, `pu_coeff`, `pv_even`, `pv_odd`: the weights as coefficients and in closed form.
* D2, `pair_wB`, `pair_wS`: their Krawtchouk sums are multiples of `D₋ ± D₊`. The proof uses the
  substitution `X ↦ −X/(4+3X)` (`PowerSeries.coeff_lhs_k3`), integration by parts
  (`coeff_mul_a`), and two identities of power series (`hv`, `hu`).
* D3, `key_even`, `key_odd`, `weight_nonneg`, `weight_zero_pos`: the weights of the shadow program
  are explicit products, nonnegative, and positive at `0`.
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

theorem coeff_E_even (t l : ℕ) :
    coeff (2 * l) (E t) = ((2 * t + 1 + l).choose (2 * t + 1) : ℚ) := by
  rw [E, show 2 * t + 2 = (2 * t + 1) + 1 by ring, PowerSeries.coeff_invOneSubSq,
    ite_eq_left (dvd_mul_right 2 l), Nat.mul_div_cancel_left l two_pos]

theorem coeff_E_odd (t r : ℕ) (h : r % 2 = 1) : coeff r (E t) = 0 := by
  rw [E, show 2 * t + 2 = (2 * t + 1) + 1 by ring, PowerSeries.coeff_invOneSubSq,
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

/-- The bound identity, with `W = (2+X)^{−2t}`:
`t R_v (2+X)^{−2t−2} = 8 (30 I₁ + 30 I₂ + (60 − 20t) X(1+X)W + (30 − 16t) XW)`. -/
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

/-- The shadow identity:
`t R_u (2+X)^{−2t−2} = 2 (30 I₂ + (30 − 16t) XW − 30 I₁ − (60 − 20t) X(1+X)W)`. -/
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
  rw [QCode.RainsGeneral.pair_eq_coeff (M := 2 * t) (by omega) (wB t) 1 (Pv * E t) _ _
    (fun j => QCode.RainsGeneral.coeff_kser _ _ j) (fun j hj => by rw [wB, ite_eq_right (by omega)])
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
  rw [QCode.RainsGeneral.pair_eq_coeff (M := 2 * t) (by omega) (wS t) 4 (Pu * E t) _ _
    (fun j => QCode.RainsGeneral.coeff_kser _ _ j) (fun j hj => by rw [wS, ite_eq_right (by omega)])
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

/-! ### D3: the weights of the shadow program -/

open QCode.RainsGeneral in
/-- The weights of the shadow program for dimension `K`, through the pairings. -/
theorem shadowLPWeightK_eq (n K : ℕ) (wB wS : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    QCode.shadowLPWeightK n K wB wS i =
      K * pair n wB (kgen n i) - 2 ^ n * wB i - K * ((-1) ^ i * pair n wS (kgen n i)) := by
  have hd : ∑ x ∈ range (n + 1), wB x * (if i = x then (2 : ℤ) ^ n else 0) = 2 ^ n * wB i := by
    rw [sum_congr rfl fun x _ => by rw [mul_ite, mul_zero], sum_ite_eq,
      ite_eq_left (mem_range.2 (Nat.lt_succ_of_le hi))]
    ring
  simp only [QCode.shadowLPWeightK, pair, krawtchouk_eq_kgen]
  rw [sum_congr rfl fun j _ => show wB j * ((K : ℤ) * (kgen n i).coeff j -
      (if i = j then (2 : ℤ) ^ n else 0)) - (K : ℤ) * wS j * ((-1) ^ i * (kgen n i).coeff j) =
      K * (wB j * (kgen n i).coeff j) - wB j * (if i = j then (2 : ℤ) ^ n else 0) -
        K * (-1) ^ i * (wS j * (kgen n i).coeff j) by ring,
    sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hd]
  ring

/-- The weights of the certificate, with `T = t 2^{2t} (2t−1)!`:
`T w_i = 720 · 2^{6t−6} E_i − T 2^{6t−1} wB_i`, `E_i = D₋(i)` (even `i`), `D₊(i)` (odd `i`). -/
theorem weight_eq (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 1) :
    (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
      (QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) i : ℚ) =
      2 ^ (6 * t - 6) * 720 * (if i % 2 = 0 then Dm t i else Dp t i) -
        (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial * 2 ^ (6 * t - 1) * (wB t i : ℚ) := by
  have hB := pair_wB t i ht hi
  have hS := pair_wS t i ht hi
  rw [shadowLPWeightK_eq _ _ _ _ hi]
  push_cast
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, ite_eq_left (Nat.even_iff.1 h)]
    linear_combination 3 * hB - 3 * hS
  · rw [h.neg_one_pow, ite_eq_right (by have := Nat.odd_iff.1 h; omega)]
    linear_combination 3 * hB + 3 * hS

/-- `∏_{k=t+1}^{3t−1} (2m − 2k) = −2^{2t−1} (2t−1)! G(t − m)` for `m ≤ t`. -/
theorem Pe_le (t m : ℕ) (ht : 1 ≤ t) (hm : m ≤ t) :
    Pe t ((2 * m : ℕ) : ℚ) = -(2 ^ (2 * t - 1) * (2 * t - 1).factorial * (G t (t - m) : ℚ)) := by
  have h := RainsFinal.prod_two_sub (t + 1) (2 * t - 1) m (by omega)
  rw [show t + 1 + (2 * t - 1) = 3 * t by omega,
    show 3 * t - 1 - m = 2 * t - 1 + (t - m) by omega] at h
  have hq := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at hq
  have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
  rw [Pe, G, mul_assoc _ ((2 * t - 1).factorial : ℚ), ← RainsFinal.desc_eq]
  push_cast
  rw [hq, hodd.neg_pow]
  ring

theorem Pe_gt (t m : ℕ) (hm : t < m) (hm' : m < 3 * t) : Pe t ((2 * m : ℕ) : ℚ) = 0 :=
  prod_eq_zero (i := m) (mem_Ico.2 ⟨by omega, hm'⟩) (by push_cast; ring)

theorem Po_odd (t m : ℕ) : Po t ((2 * m + 1 : ℕ) : ℚ) = Pe t ((2 * m : ℕ) : ℚ) :=
  prod_congr rfl fun _ _ => by push_cast; ring

/-- `T = t 2^{2t} (2t−1)!`. -/
theorem T_pos (t : ℕ) (ht : 1 ≤ t) : (0 : ℚ) < (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial := by
  have : (0 : ℚ) < t := by exact_mod_cast ht
  positivity

theorem pow_facts (t : ℕ) (ht : 1 ≤ t) :
    (2 : ℚ) ^ (2 * t) = 2 ^ (2 * t - 1) * 2 ∧ (2 : ℚ) ^ (6 * t - 1) = 2 ^ (6 * t - 6) * 32 ∧
      (2 : ℚ) ^ (6 * t + 2) = 2 ^ (6 * t - 6) * 256 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_succ]; congr 1; omega
  · rw [show (32 : ℚ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  · rw [show (256 : ℚ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega

/-- The even weights: `2t(2t+1) T w_{2m} = T 2^{6t+2} G(t−m) (t−m)(8m+2t+13)`, `m ≤ t`. -/
theorem key_even (t m : ℕ) (ht : 1 ≤ t) (hm : m ≤ t) :
    2 * (t : ℚ) * (2 * t + 1) * ((t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
      (QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) (2 * m) : ℚ)) =
      (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial * 2 ^ (6 * t + 2) * (G t (t - m) : ℚ) *
        ((t - m : ℕ) : ℚ) * (8 * m + 2 * t + 13) := by
  have hW := weight_eq t (2 * m) ht (by omega)
  rw [ite_eq_left (by omega)] at hW
  have hE : Dm t ((2 * m : ℕ) : ℚ) = (2 * (2 * (m : ℚ)) - 16 * t / 3) *
      -(2 ^ (2 * t - 1) * (2 * t - 1).factorial * (G t (t - m) : ℚ)) := by
    rw [Dm, Pe_le t m ht hm]; push_cast; ring
  have hwB : (wB t (2 * m) : ℚ) = (pv t (2 * (t - m)) : ℚ) := by
    rw [wB, ite_eq_left (by omega), show 2 * t - 2 * m = 2 * (t - m) by omega]; push_cast; rfl
  have hpv := pv_even t (t - m) ht
  obtain ⟨p1, p2, p3⟩ := pow_facts t ht
  rw [p1, p2] at hW
  rw [p1, p3]
  rw [Nat.cast_sub hm] at hpv ⊢
  linear_combination (2 * (t : ℚ) * (2 * t + 1)) * hW +
    (2 * (t : ℚ) * (2 * t + 1) * 2 ^ (6 * t - 6) * 720) * hE -
    (2 * (t : ℚ) * (2 * t + 1) * ((t : ℚ) * (2 ^ (2 * t - 1) * 2) * (2 * t - 1).factorial *
      (2 ^ (6 * t - 6) * 32))) * hwB -
    ((t : ℚ) * (2 ^ (2 * t - 1) * 2) * (2 * t - 1).factorial * (2 ^ (6 * t - 6) * 32)) * hpv

/-- The odd weights: `2t(2t+1) T w_{2m+1} = T 2^{6t+2} G(t−m) q(m)`, `m < t`, with
`q(m) = 16t² + 20t − 2tm − 17m − 8m²`. -/
theorem key_odd (t m : ℕ) (ht : 1 ≤ t) (hm : m < t) :
    2 * (t : ℚ) * (2 * t + 1) * ((t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
      (QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) (2 * m + 1) : ℚ)) =
      (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial * 2 ^ (6 * t + 2) * (G t (t - m) : ℚ) *
        (16 * t ^ 2 + 20 * t - 2 * t * m - 17 * m - 8 * m ^ 2) := by
  have hW := weight_eq t (2 * m + 1) ht (by omega)
  rw [ite_eq_right (by omega)] at hW
  have hE : Dp t ((2 * m + 1 : ℕ) : ℚ) = (2 * (2 * (m : ℚ) + 1) - (76 * t + 30) / 15) *
      -(2 ^ (2 * t - 1) * (2 * t - 1).factorial * (G t (t - m) : ℚ)) := by
    rw [Dp, Po_odd, Pe_le t m ht hm.le]; push_cast; ring
  have hwB : (wB t (2 * m + 1) : ℚ) = (pv t (2 * (t - 1 - m) + 1) : ℚ) := by
    rw [wB, ite_eq_left (by omega), show 2 * t - (2 * m + 1) = 2 * (t - 1 - m) + 1 by omega]
    push_cast; rfl
  have hpv := pv_odd t (t - 1 - m) ht
  rw [show t - 1 - m + 1 = t - m by omega] at hpv
  obtain ⟨p1, p2, p3⟩ := pow_facts t ht
  rw [p1, p2] at hW
  rw [p1, p3]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hpv
  push_cast at hpv
  linear_combination (2 * (t : ℚ) * (2 * t + 1)) * hW +
    (2 * (t : ℚ) * (2 * t + 1) * 2 ^ (6 * t - 6) * 720) * hE -
    (2 * (t : ℚ) * (2 * t + 1) * ((t : ℚ) * (2 ^ (2 * t - 1) * 2) * (2 * t - 1).factorial *
      (2 ^ (6 * t - 6) * 32))) * hwB -
    ((t : ℚ) * (2 ^ (2 * t - 1) * 2) * (2 * t - 1).factorial * (2 ^ (6 * t - 6) * 32)) * hpv

theorem G_pos (t l : ℕ) : 0 < G t l := Nat.choose_pos (by omega)

theorem nonneg_of_key (t : ℕ) (ht : 1 ≤ t) (z : ℤ) (R : ℚ) (hR : 0 ≤ R)
    (h : 2 * (t : ℚ) * (2 * t + 1) * ((t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial * (z : ℚ)) =
      R) : 0 ≤ z := by
  have hT := T_pos t ht
  have h2 : (0 : ℚ) < 2 * (t : ℚ) * (2 * t + 1) := by
    have : (0 : ℚ) < t := by exact_mod_cast ht
    positivity
  have h3 := (mul_nonneg_iff_of_pos_left h2).1 (h ▸ hR)
  exact_mod_cast (mul_nonneg_iff_of_pos_left hT).1 h3

/-- **D3:** every weight of the shadow program at length `6t − 1`, `K = 3`, is nonnegative. -/
theorem weight_nonneg (t i : ℕ) (ht : 1 ≤ t) (hi : i ≤ 6 * t - 1) :
    0 ≤ QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) i := by
  have hT := T_pos t ht
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rcases le_or_gt m t with hm | hm
    · refine nonneg_of_key t ht _ _ ?_ (key_even t m ht hm)
      have := G_pos t (t - m)
      positivity
    · have hW := weight_eq t (2 * m) ht hi
      rw [ite_eq_left (by omega), Dm, Pe_gt t m hm (by omega), wB, ite_eq_right (by omega)] at hW
      push_cast at hW
      have h0 : (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
          (QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) (2 * m) : ℚ) = 0 := by
        rw [hW]; ring
      exact_mod_cast ((mul_eq_zero.1 h0).resolve_left hT.ne').ge
  · rcases lt_trichotomy m t with hm | rfl | hm
    · refine nonneg_of_key t ht _ _ ?_ (key_odd t m ht hm)
      have := G_pos t (t - m)
      have hq : (0 : ℚ) < 16 * t ^ 2 + 20 * t - 2 * t * m - 17 * m - 8 * m ^ 2 := by
        have h1 : (m : ℚ) + 1 ≤ t := by exact_mod_cast hm
        have h0 : (0 : ℚ) ≤ m := by positivity
        nlinarith
      positivity
    · have hW := weight_eq m (2 * m + 1) ht hi
      rw [ite_eq_right (by omega), Dp, Po_odd, Pe_le m m ht le_rfl, wB,
        ite_eq_right (by omega), Nat.sub_self, G, add_zero, Nat.choose_self] at hW
      have h0 : 0 ≤ (m : ℚ) * 2 ^ (2 * m) * (2 * m - 1).factorial *
          (QCode.shadowLPWeightK (6 * m - 1) 3 (wB m) (wS m) (2 * m + 1) : ℚ) := by
        rw [hW]; push_cast
        have : (0 : ℚ) < m := by exact_mod_cast ht
        have e : (2 * (2 * (m : ℚ) + 1) - (76 * m + 30) / 15) = -(16 * m / 15) := by ring
        rw [e]
        have : (0 : ℚ) ≤ 2 ^ (6 * m - 6) * 720 * (16 * m / 15) *
            (2 ^ (2 * m - 1) * (2 * m - 1).factorial) := by positivity
        linarith
      exact_mod_cast (mul_nonneg_iff_of_pos_left hT).1 h0
    · have hW := weight_eq t (2 * m + 1) ht hi
      rw [ite_eq_right (by omega), Dp, Po_odd, Pe_gt t m hm (by omega), wB,
        ite_eq_right (by omega)] at hW
      push_cast at hW
      have h0 : (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial *
          (QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) (2 * m + 1) : ℚ) = 0 := by
        rw [hW]; ring
      exact_mod_cast ((mul_eq_zero.1 h0).resolve_left hT.ne').ge

/-- **D3:** the weight at `0` is positive. -/
theorem weight_zero_pos (t : ℕ) (ht : 1 ≤ t) :
    0 < QCode.shadowLPWeightK (6 * t - 1) 3 (wB t) (wS t) 0 := by
  have h := key_even t 0 ht (Nat.zero_le _)
  rw [mul_zero] at h
  have hT := T_pos t ht
  have h2 : (0 : ℚ) < 2 * (t : ℚ) * (2 * t + 1) := by
    have : (0 : ℚ) < t := by exact_mod_cast ht
    positivity
  have hR : (0 : ℚ) < (t : ℚ) * 2 ^ (2 * t) * (2 * t - 1).factorial * 2 ^ (6 * t + 2) *
      (G t (t - 0) : ℚ) * ((t - 0 : ℕ) : ℚ) * (8 * (0 : ℕ) + 2 * t + 13) := by
    have := G_pos t (t - 0)
    have : (0 : ℚ) < ((t - 0 : ℕ) : ℚ) := by rw [Nat.sub_zero]; exact_mod_cast ht
    positivity
  rw [← h] at hR
  exact_mod_cast (mul_pos_iff_of_pos_left hT).1 ((mul_pos_iff_of_pos_left h2).1 hR)

theorem wS_nonneg (t j : ℕ) : 0 ≤ wS t j := by
  unfold wS; split_ifs <;> positivity

end RainsK3

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **Rains' "Moreover", dimension part, for every `t`** (E. M. Rains, *Quantum shadow
enumerators*, quant-ph/9611001, Theorem 15): there is no `((6t − 1, K, 2t + 1))` qubit code with
`K ≥ 3`, impure and nonadditive codes included.

Theorem 15 reads, verbatim: "Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
((6m − 1, 1, 2m + 1)) (in particular, K = 2)." Proved here: the dimension statement, `K ≤ 2`.
Not proved: that the code is the even subcode of a `((6m − 1, 1, 2m + 1))` code. -/
theorem not_distGE_of_card_eq_six_mul_sub_one (t : ℕ) (ht : 1 ≤ t)
    (hn : Fintype.card ι = 6 * t - 1) (hK : 3 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q (2 * t + 1) := by
  refine Q.not_distGE_of_shadowLPK (by norm_num) hK (RainsK3.wB t) (RainsK3.wS t)
    (fun j _ hj => ?_) (fun j _ => RainsK3.wS_nonneg t j) ?_ (fun i hi _ => ?_)
  · rw [RainsK3.wB, ite_eq_right (by omega)]
  · rw [hn]; exact RainsK3.weight_zero_pos t ht
  · rw [hn]; exact RainsK3.weight_nonneg t i ht (by have := mem_range.1 hi; omega)

end QCode
