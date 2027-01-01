/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.LHS

/-!
# Rains' even-distance certificate: the left sides after `X ↦ −X/(4+3X)`

For a linear `P = p₀ + p₁X`, `E = (1 − X²)^{−(2t+2)}` and `i ≤ n = 6t + 3`:

`[X^{2t+1}] P E (1+3X)^{n−i} (1−X)^i`
`  = −2^{6t+2} [X^{2t+1}] (p₀D − p₁X) (1+X)^{i−2t−2} (2+X)^{−2t−2}`,

with `D = 4 + 3X` (`PowerSeries.coeff_lhs_even_eq`). This is the change of variables
`PowerSeries.coeff_eq_coeff_subst` with `u = −1/(4+3X)`, as in `PowerSeries.coeff_lhs_eq`; at
`n = 6t + 3` every power of `4 + 3X` cancels.
-/

open Finset PowerSeries

namespace PowerSeries

/-- **The left side of the even-distance certificate after the substitution.** -/
theorem coeff_lhs_even_eq (t : ℕ) (i : ℕ) (hi : i ≤ 6 * t + 3) (p₀ p₁ : ℚ) :
    coeff (2 * t + 1) ((C p₀ + C p₁ * X) * ((1 - X ^ 2) ^ (2 * t + 2))⁻¹ *
      (1 + C 3 * X) ^ (6 * t + 3 - i) * (1 - X) ^ i) =
    -2 ^ (6 * t + 2) * coeff (2 * t + 1) ((C p₀ * d4 - C p₁ * X) *
      binomialSeries ℚ ((i : ℚ) - 2 * t - 2) * w2 ^ (2 * t + 2)) := by
  set n := 6 * t + 3
  let u : ℚ⟦X⟧ˣ := Units.mkOfMulEqOne (-w4) (-d4) (by rw [neg_mul_neg, mul_comm, d4_mul])
  have hφ : HasSubst (X * u.val) := hasSubst_X_mul u
  set f : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom (R := ℚ) hφ
  have hf : ∀ g : ℚ⟦X⟧, g.subst (X * u.val) = f g := fun g => (congrFun (coe_substAlgHom hφ) g).symm
  have hfX : f X = -(X * w4) := by rw [← hf, subst_X hφ]; simp [u]
  have hfC : ∀ c : ℚ, f (C c) = C c := fun c => by
    rw [show (C c : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ c from rfl, AlgHom.commutes]
  have hD := d4_mul
  have h3 : f (1 + C 3 * X) = C 4 * w4 := by
    rw [map_add, map_one, map_mul, hfC, hfX]; simp only [d4, map_ofNat] at hD ⊢
    linear_combination -hD
  have hm : f (1 - X) = C 4 * (1 + X) * w4 := by
    rw [map_sub, map_one, hfX]; simp only [d4, map_ofNat] at hD ⊢
    linear_combination -hD
  have hp : f (1 + X) = C 2 * (C 2 + X) * w4 := by
    rw [map_add, map_one, hfX]; simp only [d4, map_ofNat] at hD ⊢
    linear_combination -hD
  have hq : f (1 - X ^ 2) = C 8 * (1 + X) * (C 2 + X) * w4 ^ 2 := by
    rw [show (1 - X ^ 2 : ℚ⟦X⟧) = (1 - X) * (1 + X) by ring, map_mul, hm, hp,
      show (C 8 : ℚ⟦X⟧) = C 4 * C 2 by rw [← map_mul]; norm_num]
    ring
  have hq0 : constantCoeff (f (1 - X ^ 2) ^ (2 * t + 2)) ≠ 0 := by
    rw [hq]; simp [w4, d4]
  have hE : f ((1 - X ^ 2) ^ (2 * t + 2))⁻¹ = (f (1 - X ^ 2) ^ (2 * t + 2))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hq0, ← map_pow, ← map_mul,
      PowerSeries.inv_mul_cancel _ (by simp), map_one]
  have hw4' : d⁄dX w4 = -(C 3 * w4 ^ 2) := by
    have h := congrArg (d⁄dX) hD
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
    simp only [d4, map_add, derivative_C, derivative_C_mul_X, smul_eq_mul, zero_add] at h hD
    linear_combination w4 * h - d⁄dX w4 * hD
  have hdφ : d⁄dX (X * u.val) = -(C 4 * w4 ^ 2) := by
    change d⁄dX (X * -w4) = _
    rw [Derivation.leibniz, derivative_X, map_neg, hw4']
    simp only [smul_eq_mul, d4, map_ofNat] at hD ⊢
    linear_combination w4 * hD
  have hP : f (C p₀ + C p₁ * X) = w4 * (C p₀ * d4 - C p₁ * X) := by
    simp only [map_add, map_mul, hfC, hfX]
    linear_combination (-(C p₀)) * hD
  have hB : binomialSeries ℚ ((i : ℚ) - 2 * t - 2) * (1 + X) ^ (2 * t + 2) = (1 + X) ^ i := by
    rw [← binomialSeries_nat (A := ℚ) (R := ℚ) (2 * t + 2), ← binomialSeries_add,
      ← binomialSeries_nat (A := ℚ) (R := ℚ) i]
    congr 1; push_cast; ring
  have hM : f (1 - X ^ 2) ^ (2 * t + 2) ≠ 0 := fun h => hq0 (by rw [h, map_zero])
  rw [coeff_eq_coeff_subst u, hf, ← coeff_C_mul,
    show (-2 ^ (6 * t + 2) : ℚ) = -(2 ^ (6 * t + 2) : ℚ) from rfl]
  congr 1
  refine mul_right_cancel₀ hM ?_
  rw [map_mul, map_mul, map_mul, hE, map_pow, map_pow, h3, hm, hP, hdφ,
    show u⁻¹.val = -d4 from rfl, hq]
  have hc : (f (1 - X ^ 2) ^ (2 * t + 2))⁻¹ * f (1 - X ^ 2) ^ (2 * t + 2) = 1 :=
    PowerSeries.inv_mul_cancel _ hq0
  rw [hq] at hc
  have hn : n = (n - i) + i := by omega
  have hw2 := pow_cancel w2_mul (2 * t + 2)
  have hd4 := pow_cancel hD (2 * t + 2)
  have hc4 : (C (-(2 ^ (6 * t + 2)) : ℚ) : ℚ⟦X⟧) * C 8 ^ (2 * t + 2) = -C 4 ^ (n + 1) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_neg]; congr 1
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
      neg_mul, ← pow_add]; congr 2; omega
  set Rr := C p₀ * d4 - C p₁ * X
  set Q := C 8 * (1 + X) * (C 2 + X) * w4 ^ 2
  have hX : (C 4 * w4) ^ (n - i) * (C 4 * (1 + X) * w4) ^ i = (C 4 * w4) ^ n * (1 + X) ^ i := by
    rw [show C 4 * (1 + X) * w4 = (C 4 * w4) * (1 + X) by ring, mul_pow (C 4 * w4) (1 + X) i,
      ← mul_assoc, ← pow_add, ← hn]
  have heven : (-d4) ^ (2 * t + 2) = d4 ^ (2 * t + 2) := Even.neg_pow ⟨t + 1, by ring⟩ d4
  have e3 : n + 3 = (2 * t + 2) + (4 * t + 4) := by omega
  calc w4 * Rr * (Q ^ (2 * t + 2))⁻¹ * (C 4 * w4) ^ (n - i) * (C 4 * (1 + X) * w4) ^ i *
        -(C 4 * w4 ^ 2) * (-d4) ^ (2 * t + 2) * Q ^ (2 * t + 2)
      = -(Rr * (1 + X) ^ i * C 4 ^ (n + 1) * w4 ^ (n + 3) * d4 ^ (2 * t + 2) *
          ((Q ^ (2 * t + 2))⁻¹ * Q ^ (2 * t + 2))) := by
        rw [show w4 * Rr * (Q ^ (2 * t + 2))⁻¹ * (C 4 * w4) ^ (n - i) *
          (C 4 * (1 + X) * w4) ^ i * -(C 4 * w4 ^ 2) * (-d4) ^ (2 * t + 2) * Q ^ (2 * t + 2) =
          w4 * Rr * (Q ^ (2 * t + 2))⁻¹ * ((C 4 * w4) ^ (n - i) *
            (C 4 * (1 + X) * w4) ^ i) * -(C 4 * w4 ^ 2) * (-d4) ^ (2 * t + 2) *
              Q ^ (2 * t + 2) by ring, hX, heven]
        ring
    _ = -(Rr * (1 + X) ^ i * C 4 ^ (n + 1) * w4 ^ (4 * t + 4)) := by
        rw [hc, mul_one, e3, pow_add w4 (2 * t + 2) (4 * t + 4)]
        congr 1
        calc _ = Rr * (1 + X) ^ i * C 4 ^ (n + 1) * w4 ^ (4 * t + 4) *
              (d4 ^ (2 * t + 2) * w4 ^ (2 * t + 2)) := by ring
          _ = _ := by rw [hd4, mul_one]
    _ = C (-(2 ^ (6 * t + 2)) : ℚ) * Rr * binomialSeries ℚ ((i : ℚ) - 2 * t - 2) *
          w2 ^ (2 * t + 2) * Q ^ (2 * t + 2) := by
        rw [show Q = C 8 * w4 ^ 2 * ((1 + X) * (C 2 + X)) by ring, mul_pow, mul_pow,
          mul_pow, ← pow_mul]
        rw [show C (-(2 ^ (6 * t + 2)) : ℚ) * Rr * binomialSeries ℚ ((i : ℚ) - 2 * t - 2) *
          w2 ^ (2 * t + 2) * (C 8 ^ (2 * t + 2) * w4 ^ (2 * (2 * t + 2)) *
            ((1 + X) ^ (2 * t + 2) * (C 2 + X) ^ (2 * t + 2))) =
          C (-(2 ^ (6 * t + 2)) : ℚ) * C 8 ^ (2 * t + 2) * Rr *
            (binomialSeries ℚ ((i : ℚ) - 2 * t - 2) * (1 + X) ^ (2 * t + 2)) *
            ((C 2 + X) ^ (2 * t + 2) * w2 ^ (2 * t + 2)) * w4 ^ (2 * (2 * t + 2)) by ring,
          hB, hw2, hc4, show 2 * (2 * t + 2) = 4 * t + 4 by ring]
        ring
    _ = _ := by ring

end PowerSeries
