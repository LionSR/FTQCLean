/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.BinomialSubst
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rains' certificate for every `t`: the right sides as coefficients

The right sides `Dm(i) ± Dp(i)` of the two transform identities of the closed-form certificate
(`docs/research/rains/rains_w_family.md`) are written as coefficients of power series in `ℚ⟦X⟧`:

* `prod_Ico_sub_two_mul`, `coeff_binomialSeries_eq`: `∏_{k=t+1}^{3t−1} (i − 2k)` is
  `2^{2t} (2t−1)! [X^{2t−1}] (1+X)^{i−2t−1} (2+X)^{−2t}`, by the change of variables `X ↦ X (2+X)`.
* `rhs_identity_plus`, `rhs_identity_minus`: after integration by parts, the combinations
  `(2i−15t+8) [·]_{a+1} ± (2i−5t) [·]_a` are coefficients `[X^{2t}] R± (1+X)^a (2+X)^{−2t−1}` with
  explicit cubics `R±`.
-/

open Finset PowerSeries

namespace PowerSeries

/-- Integration by parts in coefficient form. -/
theorem coeff_derivative_mul (F G : ℚ⟦X⟧) (N : ℕ) :
    coeff N (d⁄dX F * G) = (N + 1) * coeff (N + 1) (F * G) - coeff N (F * d⁄dX G) := by
  have h := congrArg (coeff N) (Derivation.leibniz (d⁄dX) F G)
  rw [coeff_derivative] at h
  simp only [smul_eq_mul, map_add] at h
  rw [mul_comm (d⁄dX F) G]
  linear_combination -h

/-- `k! [X^k] (1+X)^x = x (x−1) ⋯ (x−k+1)`, from the differential equation. -/
theorem coeff_binomialSeries_mul_factorial (x : ℚ) (k : ℕ) :
    coeff k (binomialSeries ℚ x) * k.factorial = ∏ j ∈ range k, (x - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := congrArg (coeff k) (binomialSeries_ode x)
    rw [coeff_one_add_X_mul_derivative, coeff_C_mul] at e
    rw [prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    linear_combination (k.factorial : ℚ) * e

/-- The inverse of `2 + X`. -/
noncomputable def w2 : ℚ⟦X⟧ := (C 2 + X)⁻¹

theorem w2_mul : (C 2 + X) * w2 = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem derivative_w2 : d⁄dX w2 = -w2 ^ 2 := by
  have h := congrArg (d⁄dX) w2_mul
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, derivative_C, derivative_X] at h
  simp only [smul_eq_mul, zero_add, mul_one] at h
  linear_combination w2 * h - d⁄dX w2 * w2_mul

/-- **The change of variables `X ↦ X (2 + X)` on `(1+X)^x`.** -/
theorem coeff_binomialSeries_eq (x : ℚ) (m : ℕ) :
    coeff m (binomialSeries ℚ x) = 2 * coeff m (binomialSeries ℚ (2 * x + 1) * w2 ^ (m + 1)) := by
  let u : ℚ⟦X⟧ˣ := Units.mkOfMulEqOne _ _ w2_mul
  have hu : u⁻¹.val = w2 := rfl
  rw [coeff_eq_coeff_subst u, show u.val = C 2 + X from rfl, binomialSeries_subst, hu]
  have hd : d⁄dX (X * (C 2 + X) : ℚ⟦X⟧) = C 2 * (1 + X) := by
    rw [Derivation.leibniz, derivative_X, map_add, derivative_C, derivative_X]
    simp only [smul_eq_mul, map_ofNat]; ring
  have hB : binomialSeries ℚ (2 * x + 1) = binomialSeries ℚ (2 * x) * (1 + X) := by
    rw [binomialSeries_add, show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp, binomialSeries_nat, pow_one]
  rw [hd, hB, ← coeff_C_mul, show (C 2 : ℚ⟦X⟧) = 2 from map_ofNat C 2]
  congr 1; ring

/-- `∏_{k=s}^{s+L−1} (i − 2k) = 2^{L+1} L! [X^L] (1+X)^{i−2s+1} (2+X)^{−L−1}`. -/
theorem prod_Ico_sub_two (s L : ℕ) (i : ℚ) :
    ∏ k ∈ Ico s (s + L), (i - 2 * k) = 2 ^ (L + 1) * L.factorial *
      coeff L (binomialSeries ℚ (i - 2 * s + 1) * w2 ^ (L + 1)) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  have h1 : ∀ j ∈ range L, (i - 2 * ((s + j : ℕ) : ℚ)) = 2 * ((i / 2 - s) - j) :=
    fun j _ => by push_cast; ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_range,
    ← coeff_binomialSeries_mul_factorial, coeff_binomialSeries_eq,
    show 2 * (i / 2 - s) + 1 = i - 2 * s + 1 by ring, pow_succ]
  ring

/-- `∏_{k=s}^{s+L−1} (i − 2k − 1) = 2^{L+1} L! [X^L] (1+X)^{i−2s} (2+X)^{−L−1}`. -/
theorem prod_Ico_sub_two_sub_one (s L : ℕ) (i : ℚ) :
    ∏ k ∈ Ico s (s + L), (i - 2 * k - 1) = 2 ^ (L + 1) * L.factorial *
      coeff L (binomialSeries ℚ (i - 2 * s) * w2 ^ (L + 1)) := by
  rw [prod_congr rfl fun (k : ℕ) _ => show i - 2 * (k : ℚ) - 1 = (i - 1) - 2 * k by ring,
    prod_Ico_sub_two, show i - 1 - 2 * s + 1 = i - 2 * s by ring]

/-- `∏_{k=t+1}^{3t−1} (i − 2k) = 2^{2t} (2t−1)! [X^{2t−1}] (1+X)^{i−2t−1} (2+X)^{−2t}`. -/
theorem prod_dm (t : ℕ) (ht : 1 ≤ t) (i : ℚ) :
    ∏ k ∈ Ico (t + 1) (3 * t), (i - 2 * k) = 2 ^ (2 * t) * (2 * t - 1).factorial *
      coeff (2 * t - 1) (binomialSeries ℚ (i - 2 * t - 1) * w2 ^ (2 * t)) := by
  rw [show 3 * t = t + 1 + (2 * t - 1) by omega, prod_Ico_sub_two,
    show 2 * t - 1 + 1 = 2 * t by omega]
  push_cast; ring_nf

/-- `∏_{k=t}^{3t−2} (i − 2k − 1) = 2^{2t} (2t−1)! [X^{2t−1}] (1+X)^{i−2t} (2+X)^{−2t}`. -/
theorem prod_dp (t : ℕ) (ht : 1 ≤ t) (i : ℚ) :
    ∏ k ∈ Ico t (3 * t - 1), (i - 2 * k - 1) = 2 ^ (2 * t) * (2 * t - 1).factorial *
      coeff (2 * t - 1) (binomialSeries ℚ (i - 2 * t) * w2 ^ (2 * t)) := by
  rw [show 3 * t - 1 = t + (2 * t - 1) by omega, prod_Ico_sub_two_sub_one,
    show 2 * t - 1 + 1 = 2 * t by omega]

/-- **Integration by parts against `(1+X)^a`:**
`a [X^{2t}] (1+X)^a X V = [X^{2t}] (1+X)^a ((2t+1)(1+X) V − (X (1+X) V)')`. -/
theorem coeff_mul_a (t : ℕ) (a : ℚ) (V : ℚ⟦X⟧) :
    a * coeff (2 * t) (binomialSeries ℚ a * (X * V)) =
      coeff (2 * t) (binomialSeries ℚ a * (C (2 * t + 1 : ℚ) * ((1 + X) * V) -
        d⁄dX (X * ((1 + X) * V)))) := by
  set B := binomialSeries ℚ a
  have hode : C a * B = (1 + X) * d⁄dX B := (binomialSeries_ode a).symm
  have h1 : a * coeff (2 * t) (B * (X * V)) = coeff (2 * t) (d⁄dX B * (X * ((1 + X) * V))) := by
    rw [← coeff_C_mul, show C a * (B * (X * V)) = (C a * B) * (X * V) by ring, hode]
    congr 1; ring
  rw [h1, coeff_derivative_mul, show B * (X * ((1 + X) * V)) = X * (B * ((1 + X) * V)) by ring,
    coeff_succ_X_mul, mul_sub, map_sub,
    show B * (C (2 * t + 1 : ℚ) * ((1 + X) * V)) = C (2 * t + 1 : ℚ) * (B * ((1 + X) * V)) by
      ring, coeff_C_mul]
  push_cast; ring

/-- The right side of the bound identity: with `i = a + 2t + 1`,
`4 ((2i−15t+8) [X^{2t−1}] (1+X)^{a+1} W + (2i−5t) [X^{2t−1}] (1+X)^a W)
  = [X^{2t}] R₊ (1+X)^a w`, `W = (2+X)^{−2t}`, `w = (2+X)^{−2t−1}`. -/
theorem rhs_identity (t : ℕ) (ht : 1 ≤ t) (a ε κ₁ κ₂ : ℚ) (R : ℚ⟦X⟧)
    (hR : R * w2 ^ (2 * t + 1) = C 4 * (C κ₁ * (X * ((1 + X) * w2 ^ (2 * t))) +
      C (ε * κ₂) * (X * w2 ^ (2 * t)) + C 2 * (C (2 * t + 1 : ℚ) * ((1 + X) * ((1 + X + C ε) *
        w2 ^ (2 * t))) - d⁄dX (X * ((1 + X) * ((1 + X + C ε) * w2 ^ (2 * t))))))) :
    4 * ((2 * a + κ₁) * coeff (2 * t - 1) (binomialSeries ℚ (a + 1) * w2 ^ (2 * t)) +
      ε * (2 * a + κ₂) * coeff (2 * t - 1) (binomialSeries ℚ a * w2 ^ (2 * t))) =
      coeff (2 * t) (R * binomialSeries ℚ a * w2 ^ (2 * t + 1)) := by
  set B := binomialSeries ℚ a
  set W := w2 ^ (2 * t)
  set Y₃ := C (2 * t + 1 : ℚ) * ((1 + X) * ((1 + X + C ε) * W)) -
    d⁄dX (X * ((1 + X) * ((1 + X + C ε) * W)))
  have hB1 : binomialSeries ℚ (a + 1) = B * (1 + X) := by
    rw [binomialSeries_add, show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp, binomialSeries_nat, pow_one]
  have hc : ∀ Y : ℚ⟦X⟧, coeff (2 * t - 1) Y = coeff (2 * t) (X * Y) := fun Y => by
    rw [show 2 * t = 2 * t - 1 + 1 by omega, coeff_succ_X_mul, Nat.add_sub_cancel]
  have ha : a * coeff (2 * t) (B * (X * ((1 + X + C ε) * W))) = coeff (2 * t) (B * Y₃) :=
    coeff_mul_a t a _
  have e1 : coeff (2 * t) (X * (B * (1 + X) * W)) = coeff (2 * t) (B * (X * ((1 + X) * W))) := by
    congr 1; ring
  have e2 : coeff (2 * t) (X * (B * W)) = coeff (2 * t) (B * (X * W)) := by congr 1; ring
  have e3 : coeff (2 * t) (B * (X * ((1 + X + C ε) * W))) =
      coeff (2 * t) (B * (X * ((1 + X) * W))) + ε * coeff (2 * t) (B * (X * W)) := by
    rw [← coeff_C_mul, ← map_add]; congr 1; ring
  have e4 : coeff (2 * t) (R * B * w2 ^ (2 * t + 1)) = 4 * (κ₁ * coeff (2 * t)
      (B * (X * ((1 + X) * W))) + ε * κ₂ * coeff (2 * t) (B * (X * W)) +
        2 * coeff (2 * t) (B * Y₃)) := by
    rw [show R * B * w2 ^ (2 * t + 1) = B * (R * w2 ^ (2 * t + 1)) by ring, hR,
      show B * (C 4 * (C κ₁ * (X * ((1 + X) * W)) + C (ε * κ₂) * (X * W) + C 2 * Y₃)) =
        C 4 * (C κ₁ * (B * (X * ((1 + X) * W))) + C (ε * κ₂) * (B * (X * W)) +
          C 2 * (B * Y₃)) by ring]
    simp only [coeff_C_mul, map_add]
  rw [hB1, hc, hc, e1, e2, e4, ← ha, e3]
  ring

theorem w2_pow_eq (t : ℕ) : w2 ^ (2 * t) = (C 2 + X) * w2 ^ (2 * t + 1) := by
  rw [pow_succ, ← mul_assoc, mul_comm (C 2 + X), mul_assoc, w2_mul, mul_one]

theorem derivative_w2_pow (t : ℕ) (ht : 1 ≤ t) :
    d⁄dX (w2 ^ (2 * t)) = -(C (2 * t : ℚ)) * w2 ^ (2 * t + 1) := by
  rw [derivative_pow, derivative_w2, show 2 * t + 1 = (2 * t - 1) + 2 by omega, pow_add]
  push_cast
  rw [show ((2 : ℚ⟦X⟧) * t) = C (2 * t : ℚ) by simp [map_ofNat]]
  ring

/-- The cubic for the bound identity (`ε = 1`, `κ₁ = 10 − 11t`, `κ₂ = 2 − t`). -/
theorem hR_plus (t : ℕ) (ht : 1 ≤ t) :
    (C (64 * t : ℚ) + C (64 * t + 48 : ℚ) * X + C (72 - 8 * t : ℚ) * X ^ 2 +
      C (24 - 12 * t : ℚ) * X ^ 3) * w2 ^ (2 * t + 1) =
    C 4 * (C (10 - 11 * t : ℚ) * (X * ((1 + X) * w2 ^ (2 * t))) +
      C (1 * (2 - t : ℚ)) * (X * w2 ^ (2 * t)) + C 2 * (C (2 * t + 1 : ℚ) * ((1 + X) *
        ((1 + X + C 1) * w2 ^ (2 * t))) -
          d⁄dX (X * ((1 + X) * ((1 + X + C 1) * w2 ^ (2 * t)))))) := by
  simp only [Derivation.leibniz, map_add, derivative_X, derivative_C, smul_eq_mul,
    Derivation.map_one_eq_zero, derivative_w2_pow t ht]
  rw [w2_pow_eq t]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
  ring

/-- The cubic for the shadow identity (`ε = −1`). -/
theorem hR_minus (t : ℕ) (ht : 1 ≤ t) :
    (C (48 - 48 * t : ℚ) * X + C (72 - 64 * t : ℚ) * X ^ 2 +
      C (24 - 12 * t : ℚ) * X ^ 3) * w2 ^ (2 * t + 1) =
    C 4 * (C (10 - 11 * t : ℚ) * (X * ((1 + X) * w2 ^ (2 * t))) +
      C (-1 * (2 - t : ℚ)) * (X * w2 ^ (2 * t)) + C 2 * (C (2 * t + 1 : ℚ) * ((1 + X) *
        ((1 + X + C (-1)) * w2 ^ (2 * t))) -
          d⁄dX (X * ((1 + X) * ((1 + X + C (-1)) * w2 ^ (2 * t)))))) := by
  simp only [Derivation.leibniz, map_add, derivative_X, derivative_C, smul_eq_mul,
    Derivation.map_one_eq_zero, derivative_w2_pow t ht]
  rw [w2_pow_eq t]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one, map_neg]
  ring

end PowerSeries
