/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.MoreoverAll
import FTQCLean.Quantum.Code.Rains.Cert

/-!
# Rains' "Moreover" for every `m`: purity, evenness, and the even-subcode structure

E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001, v2; IEEE Trans. Inform. Theory 45
(1999), 2361–2366), Theorem 15, verbatim:

> If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 if l < 5, and
> d ≤ 2m + 2 if l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
> ((6m − 1, 1, 2m + 1)) (in particular, K = 2).

The first sentence is proved in `FTQCLean.Quantum.Code.Rains.EvenFinal`
(`QCode.rains_theorem_fifteen`), and the dimension bound `K ≤ 2` of the "Moreover" sentence is
proved in `FTQCLean.Quantum.Code.Rains.MoreoverAll` (`QCode.not_distGE_of_card_eq_six_mul_sub_one`).

This file proves the **purity, evenness, shadow-equals-dual, and stabilizer even-subcode
structural theorem** of the "Moreover" sentence for **every `m ≥ 1`**, including impure and
nonadditive codes:

* For every `((6m − 1, K, 2m + 1))` qubit quantum code `Q` (`m ≥ 1`, `K ≥ 2`, impure and
  nonadditive included):
  * `QCode.finrank_eq_two_of_card_eq_six_mul_sub_one`: `K = 2`;
  * `QCode.isPure_of_card_eq_six_mul_sub_one`: `Q` is **pure** (`A_j = B_j = 0` for
    `0 < j < 2m + 1`);
  * `QCode.weightCoeff_eq_zero_of_odd_of_card_eq_six_mul_sub_one`: `Q` is **even** (`A_i = 0`
    for every odd `i`);
  * `QCode.shadowCoeff_eq_dualWeightCoeff_of_card_eq_six_mul_sub_one`: the shadow enumerator
    equals the dual weight enumerator (`Sh_j = B_j` for every `j`);
  * `QCode.enumerators_eq_of_card_eq_six_mul_sub_one`: **uniqueness of the extremal weight
    enumerators**: any two `((6m − 1, K ≥ 2, 2m + 1))` codes (impure and nonadditive included)
    have identical `A_j`, `B_j`, and `Sh_j` for every `j`.
* For every `[[6m − 1, k, 2m + 1]]` qubit stabilizer code `S` (`m ≥ 1`, `k ≥ 1`, possibly
  degenerate a priori):
  * `StabCode.exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one`: `k = 1`, `S` is
    nondegenerate and even, and there exists a self-dual `[[6m − 1, 0, 2m + 1]]` stabilizer code
    `C` (`C.numLogical = 0`, `Symp.IsSelfDual C.hat`, `C.codeSpace.IsPure (2 * m + 1)`, every
    nonzero `v ∈ C.hat` has weight `≥ 2m + 1`) whose even-weight subcode is literally `S`
    (`P ∈ S ↔ P ∈ C ∧ Even P.weight`, preserving all Pauli phases).

## Proof overview

For any `((6m − 1, 2, 2m + 1))` code `Q`, combining the homogeneous MacWilliams identity
(`QCode.macWilliams_enumerator`) and shadow identity (`QCode.shadow_macWilliams_enumerator`) at
`(1 − 3y, ±(1 + y))` yields the polynomial identity

`∑_{k=0}^{3m−1} Sh_{6m−2−2k} (1 − 3y)^{2k+1} (1 + y)^{6m−2−2k} = 2^{6m−2} (2 A(1, y) − B(1, y))`.

Under the formal power series substitution `φ(X) = 8 X (1 − X) / (1 + X)²` (so
`1 − φ(X) = (1 − 3X)² / (1 + X)²` and `φ'(X) = 8 (1 − 3X) / (1 + X)³`),
`PowerSeries.coeff_eq_coeff_subst` applied to `(1 − X)^k` at degrees `r = 2m` and `r = 2m − 1`
gives two exact identities relating `∑_k Sh_{6m−2−2k} C(k, r)` to coefficients of
`(2 A(1, X) − B(1, X))` against `(1 + X)² (1 − X²)^{−(2m+1)}` and `(1 − X) (1 − X²)^{−(2m+1)}`.
Because `B_j = A_j` for all `j ≤ 2m`, only `A_0, …, A_{2m}` contribute. Forming the combination
`2m · [r = 2m] + (m − 1) · [r = 2m − 1]` produces:

* on the left-hand side:
  `∑_{k=0}^{3m−1} Sh_{6m−2−2k} (k − (3m − 2)) C(k, 2m − 1) ≤ C(3m − 1, 2m − 1) Sh_0`
  `≤ C(3m − 1, 2m − 1)`,
  because every term with `k ≤ 3m − 2` is nonpositive and `Sh_0 ≤ 1` (with `1 − Sh_0` proportional
  to `∑_{i odd} A_i`);
* on the right-hand side:
  `C(3m − 1, 2m − 1) + ∑_{j=1}^{2m} c_j A_j ≥ C(3m − 1, 2m − 1)`
  with every `c_j > 0` in explicit closed binomial form.

Equality is forced throughout, yielding `Sh_0 = 1` (hence `A_i = 0` for all odd `i` and
`Sh_j = B_j`) and `A_j = 0` for `1 ≤ j ≤ 2m` (purity). For stabilizer codes, extending `S` by a
Hermitian odd-weight logical operator from `Symp.dual S.hat \ S.hat` produces the self-dual
`[[6m − 1, 0, 2m + 1]]` code `C` whose even-weight subcode is `S`.
-/

open Finset Module PowerSeries

namespace RainsEvenSubcode

/-! ### Part 1: Real power-series change of variables `X ↦ 8 X (1 − X) / (1 + X)²` -/

/-- `1 + X` in `ℝ⟦X⟧`. -/
noncomputable def d1p : ℝ⟦X⟧ := 1 + X

/-- `(1 + X)⁻¹` in `ℝ⟦X⟧`. -/
noncomputable def w1p : ℝ⟦X⟧ := d1p⁻¹

/-- `1 − X` in `ℝ⟦X⟧`. -/
noncomputable def d1m : ℝ⟦X⟧ := 1 - X

/-- `(1 − X)⁻¹` in `ℝ⟦X⟧`. -/
noncomputable def w1m : ℝ⟦X⟧ := d1m⁻¹

theorem d1p_mul : d1p * w1p = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [d1p])

theorem d1m_mul : d1m * w1m = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [d1m])

private theorem pow_cancel_R {x y : ℝ⟦X⟧} (h : x * y = 1) (k : ℕ) : x ^ k * y ^ k = 1 := by
  rw [← mul_pow, h, one_pow]

/-- The unit `u = 8 (1 − X) (1 + X)⁻²` of `ℝ⟦X⟧`. -/
noncomputable def uW : ℝ⟦X⟧ˣ :=
  Units.mkOfMulEqOne (C 8 * d1m * w1p ^ 2) (C (8 : ℝ)⁻¹ * w1m * d1p ^ 2) (by
    have h1 : d1m * w1m = 1 := d1m_mul
    have h2 : d1p ^ 2 * w1p ^ 2 = 1 := pow_cancel_R d1p_mul 2
    have h8 : (C (8 : ℝ) : ℝ⟦X⟧) * C (8 : ℝ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    calc (C 8 * d1m * w1p ^ 2) * (C (8 : ℝ)⁻¹ * w1m * d1p ^ 2)
        = (C 8 * C (8 : ℝ)⁻¹) * (d1m * w1m) * (d1p ^ 2 * w1p ^ 2) := by ring
      _ = 1 := by rw [h8, h1, h2]; ring)

theorem derivative_w1p : d⁄dX w1p = -w1p ^ 2 := by
  have h := congrArg (d⁄dX) d1p_mul
  have hd := d1p_mul
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
  simp only [d1p, map_add, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, zero_add] at h hd
  linear_combination w1p * h - d⁄dX w1p * hd

theorem one_sub_X_mul_uW : 1 - X * uW.val = (1 - C 3 * X) ^ 2 * w1p ^ 2 := by
  have h2 : d1p ^ 2 * w1p ^ 2 = 1 := pow_cancel_R d1p_mul 2
  change 1 - X * (C 8 * d1m * w1p ^ 2) = _
  simp only [d1m, d1p] at h2 ⊢
  rw [show (C 8 : ℝ⟦X⟧) = 8 from map_ofNat C 8, show (C 3 : ℝ⟦X⟧) = 3 from map_ofNat C 3]
  linear_combination -h2

theorem derivative_X_mul_uW : d⁄dX (X * uW.val) = C 8 * (1 - C 3 * X) * w1p ^ 3 := by
  change d⁄dX (X * (C 8 * d1m * w1p ^ 2)) = _
  simp only [d1m, Derivation.leibniz, derivative_X, derivative_C, derivative_pow, derivative_w1p,
    map_sub, Derivation.map_one_eq_zero, smul_eq_mul]
  rw [show (C 8 : ℝ⟦X⟧) = 8 from map_ofNat C 8, show (C 3 : ℝ⟦X⟧) = 3 from map_ofNat C 3]
  have h := d1p_mul
  simp only [d1p] at h
  linear_combination -(8 * (1 - 2 * X) * w1p ^ 2) * h

/-- `[X^r] (1 − X)^k = (-1)^r C(k, r)` in `ℝ⟦X⟧`. -/
theorem coeff_one_sub_X_pow (k r : ℕ) :
    coeff r ((1 - X : ℝ⟦X⟧) ^ k) = (-1 : ℝ) ^ r * (k.choose r : ℝ) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ i ∈ range (k + 1),
      coeff r ((-X : ℝ⟦X⟧) ^ i * (k.choose i : ℝ⟦X⟧)) =
        if i = r then (-1 : ℝ) ^ r * (k.choose r : ℝ) else 0 := by
    intro i _
    rw [show (-X : ℝ⟦X⟧) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow, ← map_natCast (C (R := ℝ)),
      mul_right_comm, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : i = r
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq']
  split_ifs with hr
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa [mem_range] using hr)]; simp

/-- **Key substitution identity** for `m ≥ 1`, `k ≤ 3m − 1`, and any `r : ℕ`:
`(-1)^r C(k, r) = 8⁻ʳ [X^r] ((1−3X)^{2k+1} (1+X)^{6m−2−2k} (1+X)^{2r−(6m−1)} (1−X)^{−r−1})`. -/
theorem choose_eq_coeff_subst (m k r : ℕ) (hm : 1 ≤ m) (hk : k ≤ 3 * m - 1) :
    (-1 : ℝ) ^ r * (k.choose r : ℝ) =
      ((8 : ℝ) ^ r)⁻¹ * coeff r (((1 - C 3 * X) ^ (2 * k + 1) * d1p ^ (6 * m - 2 - 2 * k)) *
        (w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
  have hs : HasSubst (X * uW.val) := hasSubst_X_mul uW
  have hsub : ((1 - X : ℝ⟦X⟧) ^ k).subst (X * uW.val) =
      (1 - C 3 * X) ^ (2 * k) * w1p ^ (2 * k) := by
    rw [subst_pow hs, subst_sub hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom hs, subst_X hs,
      one_sub_X_mul_uW, mul_pow, ← pow_mul, ← pow_mul]
  have huinv : (uW⁻¹.val : ℝ⟦X⟧) ^ (r + 1) =
      C ((8 : ℝ) ^ (r + 1))⁻¹ * w1m ^ (r + 1) * d1p ^ (2 * r + 2) := by
    change (C (8 : ℝ)⁻¹ * w1m * d1p ^ 2) ^ (r + 1) = _
    rw [mul_pow, mul_pow, ← map_pow, inv_pow, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by ring]
  have hc8 : (C (8 : ℝ) : ℝ⟦X⟧) * C ((8 : ℝ) ^ (r + 1))⁻¹ = C ((8 : ℝ) ^ r)⁻¹ := by
    rw [← map_mul]; congr 1
    rw [pow_succ, mul_inv, mul_comm ((8 : ℝ) ^ r)⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num),
      one_mul]
  have hcancel2 : w1p ^ 2 * d1p ^ 2 = 1 := by
    rw [mul_comm]; exact pow_cancel_R d1p_mul 2
  have hsplit : 6 * m - 1 = (2 * k + 1) + (6 * m - 2 - 2 * k) := by omega
  have hcancelk : d1p ^ (6 * m - 2 - 2 * k) * w1p ^ (6 * m - 1) = w1p ^ (2 * k + 1) := by
    rw [hsplit, pow_add]
    calc d1p ^ (6 * m - 2 - 2 * k) * (w1p ^ (2 * k + 1) * w1p ^ (6 * m - 2 - 2 * k))
        = w1p ^ (2 * k + 1) * (d1p ^ (6 * m - 2 - 2 * k) * w1p ^ (6 * m - 2 - 2 * k)) := by ring
      _ = w1p ^ (2 * k + 1) := by rw [pow_cancel_R d1p_mul, mul_one]
  have hser : ((1 - X : ℝ⟦X⟧) ^ k).subst (X * uW.val) * d⁄dX (X * uW.val) *
      (uW⁻¹.val : ℝ⟦X⟧) ^ (r + 1) =
      C ((8 : ℝ) ^ r)⁻¹ * (((1 - C 3 * X) ^ (2 * k + 1) * d1p ^ (6 * m - 2 - 2 * k)) *
        (w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
    rw [hsub, derivative_X_mul_uW, huinv]
    calc (1 - C 3 * X) ^ (2 * k) * w1p ^ (2 * k) * (C 8 * (1 - C 3 * X) * w1p ^ 3) *
          (C ((8 : ℝ) ^ (r + 1))⁻¹ * w1m ^ (r + 1) * d1p ^ (2 * r + 2))
        = (C 8 * C ((8 : ℝ) ^ (r + 1))⁻¹) * (1 - C 3 * X) ^ (2 * k + 1) * w1p ^ (2 * k + 1) *
            (w1p ^ 2 * d1p ^ 2) * d1p ^ (2 * r) * w1m ^ (r + 1) := by
          rw [pow_succ (1 - C 3 * X) (2 * k), pow_succ w1p (2 * k),
            pow_add d1p (2 * r) 2, show (3 : ℕ) = 1 + 2 from rfl, pow_add w1p 1 2, pow_one]
          ring
      _ = C ((8 : ℝ) ^ r)⁻¹ * ((1 - C 3 * X) ^ (2 * k + 1) *
            (d1p ^ (6 * m - 2 - 2 * k) * w1p ^ (6 * m - 1)) * d1p ^ (2 * r) * w1m ^ (r + 1)) := by
          rw [hc8, hcancel2, mul_one, hcancelk]; ring
      _ = _ := by ring
  rw [← coeff_one_sub_X_pow k r, coeff_eq_coeff_subst uW ((1 - X : ℝ⟦X⟧) ^ k) r, hser, coeff_C_mul]

/-- `(1 − X²)⁻⁽ᵈ⁺¹⁾` in `ℝ⟦X⟧`. -/
noncomputable def E (d : ℕ) : ℝ⟦X⟧ := ((1 - X ^ 2 : ℝ⟦X⟧) ^ (d + 1))⁻¹

theorem E_eq_w1p_mul_w1m (d : ℕ) : E d = w1p ^ (d + 1) * w1m ^ (d + 1) := by
  symm
  rw [E, PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  have h1 : (1 - X ^ 2 : ℝ⟦X⟧) = d1p * d1m := by simp only [d1p, d1m]; ring
  rw [h1, mul_pow]
  calc w1p ^ (d + 1) * w1m ^ (d + 1) * (d1p ^ (d + 1) * d1m ^ (d + 1))
      = (d1p ^ (d + 1) * w1p ^ (d + 1)) * (d1m ^ (d + 1) * w1m ^ (d + 1)) := by ring
    _ = 1 := by rw [pow_cancel_R d1p_mul, pow_cancel_R d1m_mul, mul_one]

theorem E_eq_expand (d : ℕ) :
    E d = expand 2 two_ne_zero ((mk 1 : ℝ⟦X⟧) ^ (d + 1)) := by
  symm
  rw [E, PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← expand_X,
    ← map_one (expand 2 two_ne_zero), ← map_sub, ← map_pow, ← map_mul, ← mul_pow,
    mk_one_mul_one_sub_eq_one, one_pow, map_one]
  exact two_ne_zero

theorem coeff_E (d r : ℕ) :
    coeff r (E d) = if 2 ∣ r then ((d + r / 2).choose d : ℝ) else 0 := by
  rw [E_eq_expand, coeff_expand, mk_one_pow_eq_mk_choose_add, coeff_mk]

theorem coeff_E_even (d l : ℕ) : coeff (2 * l) (E d) = ((d + l).choose d : ℝ) := by
  rw [coeff_E, ite_eq_left (dvd_mul_right 2 l), Nat.mul_div_cancel_left l two_pos]

theorem coeff_E_odd (d l : ℕ) : coeff (2 * l + 1) (E d) = 0 := by
  rw [coeff_E, ite_eq_right (by omega)]

/-- Kernel simplification at `r = 2m`:
`w1p^{6m−1} · d1p^{4m} · w1m^{2m+1} = (1 + 2X + X²) · E (2m)`. -/
theorem kernel_even (m : ℕ) (hm : 1 ≤ m) :
    w1p ^ (6 * m - 1) * d1p ^ (2 * (2 * m)) * w1m ^ (2 * m + 1) =
      (1 + C 2 * X + X ^ 2) * E (2 * m) := by
  rw [E_eq_w1p_mul_w1m]
  have h1 : w1p ^ (6 * m - 1) * d1p ^ (2 * (2 * m)) = w1p ^ (2 * m - 1) := by
    rw [show 6 * m - 1 = (2 * m - 1) + 2 * (2 * m) by omega, pow_add]
    calc w1p ^ (2 * m - 1) * w1p ^ (2 * (2 * m)) * d1p ^ (2 * (2 * m))
        = w1p ^ (2 * m - 1) * (d1p ^ (2 * (2 * m)) * w1p ^ (2 * (2 * m))) := by ring
      _ = w1p ^ (2 * m - 1) := by rw [pow_cancel_R d1p_mul, mul_one]
  have h2 : d1p ^ 2 * w1p ^ (2 * m + 1) = w1p ^ (2 * m - 1) := by
    rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]
    calc d1p ^ 2 * (w1p ^ (2 * m - 1) * w1p ^ 2)
        = w1p ^ (2 * m - 1) * (d1p ^ 2 * w1p ^ 2) := by ring
      _ = w1p ^ (2 * m - 1) := by rw [pow_cancel_R d1p_mul, mul_one]
  have h3 : (1 + C 2 * X + X ^ 2 : ℝ⟦X⟧) = d1p ^ 2 := by
    simp only [d1p]; rw [show (C 2 : ℝ⟦X⟧) = 2 from map_ofNat C 2]; ring
  rw [h1, h3, ← mul_assoc, h2]

/-- Kernel simplification at `r = 2m − 1`:
`w1p^{6m−1} · d1p^{4m−2} · w1m^{2m} = (1 − X) · E (2m)`. -/
theorem kernel_odd (m : ℕ) (hm : 1 ≤ m) :
    w1p ^ (6 * m - 1) * d1p ^ (2 * (2 * m - 1)) * w1m ^ (2 * m - 1 + 1) =
      (1 - X) * E (2 * m) := by
  rw [E_eq_w1p_mul_w1m]
  have h1 : w1p ^ (6 * m - 1) * d1p ^ (2 * (2 * m - 1)) = w1p ^ (2 * m + 1) := by
    rw [show 6 * m - 1 = (2 * m + 1) + 2 * (2 * m - 1) by omega, pow_add]
    calc w1p ^ (2 * m + 1) * w1p ^ (2 * (2 * m - 1)) * d1p ^ (2 * (2 * m - 1))
        = w1p ^ (2 * m + 1) * (d1p ^ (2 * (2 * m - 1)) * w1p ^ (2 * (2 * m - 1))) := by ring
      _ = w1p ^ (2 * m + 1) := by rw [pow_cancel_R d1p_mul, mul_one]
  have h2 : d1m * w1m ^ (2 * m + 1) = w1m ^ (2 * m) := by
    rw [pow_succ, ← mul_assoc, mul_comm d1m (w1m ^ (2 * m)), mul_assoc, d1m_mul, mul_one]
  rw [h1, show 2 * m - 1 + 1 = 2 * m by omega, ← h2]
  simp only [d1m]; ring

/-! ### Part 2: Closed-form RHS weights and positivity -/

/-- Coefficient of `X^l` in `(1 + 2X + X²) (1 − X²)^{−(2m+1)}`. -/
theorem coeff_sq_E (m l : ℕ) :
    coeff l ((1 + C 2 * X + X ^ 2) * E (2 * m)) =
      if l % 2 = 0 then
        ((2 * m + l / 2).choose (2 * m) : ℝ) +
          if 2 ≤ l then ((2 * m + l / 2 - 1).choose (2 * m) : ℝ) else 0
      else
        2 * ((2 * m + l / 2).choose (2 * m) : ℝ) := by
  have h1 : (1 + C 2 * X + X ^ 2) * E (2 * m) =
      E (2 * m) + C 2 * (X ^ 1 * E (2 * m)) + X ^ 2 * E (2 * m) := by ring
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, h1, map_add, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_E_even]
    rcases k with _ | k
    · simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
        coeff_E_odd, coeff_E_even, show 2 * m + (k + 1) - 1 = 2 * m + k by omega]
      ring
  · rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, h1, map_add, map_add,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_E_odd, ite_eq_left (by omega),
      show 2 * k + 1 - 1 = 2 * k by omega, coeff_E_even]
    rcases k with _ | k
    · simp
    · rw [ite_eq_left (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, coeff_E_odd]
      ring

/-- Coefficient of `X^l` in `(1 − X) (1 − X²)^{−(2m+1)}`. -/
theorem coeff_sub_E (m l : ℕ) :
    coeff l ((1 - X) * E (2 * m)) =
      if l % 2 = 0 then ((2 * m + l / 2).choose (2 * m) : ℝ)
      else -((2 * m + l / 2).choose (2 * m) : ℝ) := by
  have h1 : (1 - X) * E (2 * m) = E (2 * m) - X ^ 1 * E (2 * m) := by ring
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, h1, map_sub, coeff_X_pow_mul',
      coeff_E_even]
    rcases k with _ | k
    · simp
    · rw [ite_eq_left (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega, coeff_E_odd, sub_zero]
  · rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, h1, map_sub, coeff_X_pow_mul',
      coeff_E_odd, ite_eq_left (by omega), show 2 * k + 1 - 1 = 2 * k by omega, coeff_E_even,
      zero_sub]

/-- The combined RHS weight on `A_j` (`0 ≤ j ≤ 2m`):
`rhsWeight m j = 2m · (1/4) · [X^{2m−j}](1+2X+X²)E(2m) + (m−1) · 2 · [X^{2m−1−j}](1−X)E(2m)`. -/
noncomputable def rhsWeight (m j : ℕ) : ℝ :=
  (2 * m : ℝ) * ((1 / 4 : ℝ) * coeff (2 * m - j) ((1 + C 2 * X + X ^ 2) * E (2 * m))) +
    ((m : ℝ) - 1) * (if j ≤ 2 * m - 1 then 2 * coeff (2 * m - 1 - j) ((1 - X) * E (2 * m)) else 0)

/-- The binomial identities `C(3m, 2m) = 3 C(3m − 1, 2m)` and
`C(3m − 1, 2m − 1) = 2 C(3m − 1, 2m)`. -/
private theorem choose_three_mul (m : ℕ) (hm : 1 ≤ m) :
    ((3 * m).choose (2 * m) : ℝ) = 3 * ((3 * m - 1).choose (2 * m) : ℝ) ∧
    ((3 * m - 1).choose (2 * m - 1) : ℝ) = 2 * ((3 * m - 1).choose (2 * m) : ℝ) := by
  have h1 : (3 * m).choose (2 * m) * m = (3 * m - 1).choose (2 * m) * (3 * m) := by
    have hb := Nat.choose_symm (show 2 * m ≤ 3 * m by omega)
    have hc := Nat.choose_symm (show 2 * m ≤ 3 * m - 1 by omega)
    rw [show 3 * m - 2 * m = m by omega] at hb
    rw [show 3 * m - 1 - 2 * m = m - 1 by omega] at hc
    have hd := Nat.add_one_mul_choose_eq (3 * m - 1) (m - 1)
    rw [show 3 * m - 1 + 1 = 3 * m by omega, show m - 1 + 1 = m by omega] at hd
    rw [← hb, ← hc]
    linarith
  have h2 : (3 * m - 1).choose (2 * m) * (2 * m) = (3 * m - 1).choose (2 * m - 1) * m := by
    have hd := Nat.choose_succ_right_eq (3 * m - 1) (2 * m - 1)
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show 3 * m - 1 - (2 * m - 1) = m by omega] at hd
    exact hd
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1' : ((3 * m).choose (2 * m) : ℝ) * m = ((3 * m - 1).choose (2 * m) : ℝ) * (3 * m) := by
    exact_mod_cast h1
  have h2' : ((3 * m - 1).choose (2 * m) : ℝ) * (2 * m) =
      ((3 * m - 1).choose (2 * m - 1) : ℝ) * m := by
    exact_mod_cast h2
  constructor
  · apply mul_right_cancel₀ hm0; linarith
  · apply mul_right_cancel₀ hm0; linarith

/-- At `j = 0`, `rhsWeight m 0 = C(3m − 1, 2m − 1)`. -/
theorem rhsWeight_zero (m : ℕ) (hm : 1 ≤ m) :
    rhsWeight m 0 = ((3 * m - 1).choose (2 * m - 1) : ℝ) := by
  rw [rhsWeight, Nat.sub_zero, Nat.sub_zero, ite_eq_left (Nat.zero_le _), coeff_sq_E, coeff_sub_E]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    show 2 * m / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega,
    show 2 * m + m = 3 * m by omega, show 2 * m + (m - 1) = 3 * m - 1 by omega]
  obtain ⟨h1, h2⟩ := choose_three_mul m hm
  linear_combination (m : ℝ) / 2 * h1 - h2

/-- For every `1 ≤ j ≤ 2m`, `rhsWeight m j > 0`. -/
theorem rhsWeight_pos (m j : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m) :
    0 < rhsWeight m j := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · -- Even `j = 2k` with `1 ≤ k ≤ m`
    have hk1 : 1 ≤ k := by omega
    have hkm : k ≤ m := by omega
    rw [rhsWeight, coeff_sq_E]
    by_cases hkeq : k = m
    · subst hkeq
      rw [Nat.sub_self, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [Nat.zero_div, add_zero, Nat.choose_self, Nat.cast_one, mul_zero]
      have : (0 : ℝ) < k := by exact_mod_cast hm
      linarith
    · have hklt : k < m := by omega
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), coeff_sub_E,
        ite_eq_right (by omega),
        show (2 * m - 2 * k) / 2 = m - k by omega,
        show (2 * m - 1 - 2 * k) / 2 = m - 1 - k by omega,
        show 2 * m + (m - k) = 3 * m - k by omega,
        show 3 * m - k - 1 = 3 * m - 1 - k by omega,
        show 2 * m + (m - 1 - k) = 3 * m - 1 - k by omega]
      -- Relation: `(m - k) * C(3m - k, 2m) = (3m - k) * C(3m - 1 - k, 2m)`
      have hrelN : (3 * m - k).choose (2 * m) * (m - k) =
          (3 * m - 1 - k).choose (2 * m) * (3 * m - k) := by
        have hb := Nat.choose_symm (show 2 * m ≤ 3 * m - k by omega)
        have hc := Nat.choose_symm (show 2 * m ≤ 3 * m - 1 - k by omega)
        rw [show 3 * m - k - 2 * m = m - k by omega] at hb
        rw [show 3 * m - 1 - k - 2 * m = m - 1 - k by omega] at hc
        have hd := Nat.add_one_mul_choose_eq (3 * m - 1 - k) (m - 1 - k)
        rw [show 3 * m - 1 - k + 1 = 3 * m - k by omega,
          show m - 1 - k + 1 = m - k by omega] at hd
        rw [← hb, ← hc]; linarith
      have hrel : ((3 * m - k).choose (2 * m) : ℝ) * ((m - k : ℕ) : ℝ) =
          ((3 * m - 1 - k).choose (2 * m) : ℝ) * ((3 * m - k : ℕ) : ℝ) := by
        exact_mod_cast hrelN
      have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - k by omega)
      have hc_pos : (0 : ℝ) < ((3 * m - 1 - k).choose (2 * m) : ℝ) := by
        exact_mod_cast Nat.choose_pos (show 2 * m ≤ 3 * m - 1 - k by omega)
      have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by
        rw [Nat.cast_sub (by omega)]
      have h3mk_cast : ((3 * m - k : ℕ) : ℝ) = 3 * (m : ℝ) - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hmk_cast, h3mk_cast] at hrel
      -- Show `2 * (m - k) * rhsWeight m (2k) = ((2m - 4)k + 4m) * C(3m - 1 - k, 2m) > 0`
      have hlin : 2 * ((m : ℝ) - k) *
          ((2 * m : ℝ) * ((1 / 4 : ℝ) * (((3 * m - k).choose (2 * m) : ℝ) +
            ((3 * m - 1 - k).choose (2 * m) : ℝ))) +
            ((m : ℝ) - 1) * (2 * -((3 * m - 1 - k).choose (2 * m) : ℝ))) =
          ((2 * (m : ℝ) - 4) * k + 4 * m) * ((3 * m - 1 - k).choose (2 * m) : ℝ) := by
        linear_combination (m : ℝ) * hrel
      have hcoeff_pos : (0 : ℝ) < (2 * (m : ℝ) - 4) * k + 4 * m := by
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        have hk0 : (0 : ℝ) ≤ k := by positivity
        nlinarith
      have hprod_pos : (0 : ℝ) < 2 * ((m : ℝ) - k) *
          ((2 * m : ℝ) * ((1 / 4 : ℝ) * (((3 * m - k).choose (2 * m) : ℝ) +
            ((3 * m - 1 - k).choose (2 * m) : ℝ))) +
            ((m : ℝ) - 1) * (2 * -((3 * m - 1 - k).choose (2 * m) : ℝ))) := by
        rw [hlin]; exact mul_pos hcoeff_pos hc_pos
      rw [hmk_cast] at hmk_pos
      exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * ((m : ℝ) - k))).1 hprod_pos
  · -- Odd `j = 2k + 1` with `0 ≤ k ≤ m - 1`
    have hkm : k ≤ m - 1 := by omega
    rw [rhsWeight, ite_eq_left (by omega), coeff_sq_E, coeff_sub_E, ite_eq_right (by omega),
      ite_eq_left (by omega), show (2 * m - (2 * k + 1)) / 2 = m - 1 - k by omega,
      show (2 * m - 1 - (2 * k + 1)) / 2 = m - 1 - k by omega,
      show 2 * m + (m - 1 - k) = 3 * m - 1 - k by omega]
    have hsimp : (2 * (m : ℝ)) * ((1 / 4 : ℝ) * (2 * ((3 * m - 1 - k).choose (2 * m) : ℝ))) +
        ((m : ℝ) - 1) * (2 * ((3 * m - 1 - k).choose (2 * m) : ℝ)) =
        (3 * (m : ℝ) - 2) * ((3 * m - 1 - k).choose (2 * m) : ℝ) := by ring
    rw [hsimp]
    have h3m2 : (0 : ℝ) < 3 * (m : ℝ) - 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hc_pos : (0 : ℝ) < ((3 * m - 1 - k).choose (2 * m) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 * m ≤ 3 * m - 1 - k by omega)
    exact mul_pos h3m2 hc_pos

/-! ### Part 3: The polynomial identity for `((6m − 1, 2, 2m + 1))` codes -/

private theorem sum_range_two_mul (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (2 * k), f j = ∑ r ∈ range k, (f (2 * r) + f (2 * r + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, add_assoc]

/-- The shadow-to-enumerator identity for any `K = 2` code on `n = 6m − 1` qubits:
`∑_{k=0}^{3m−1} Sh_{6m−2−2k} (1 − 3y)^{2k+1} (1 + y)^{6m−2−2k} = 2^{6m−2} (2 A(1, y) − B(1, y))`. -/
theorem shadow_even_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))
    (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hK : finrank ℂ Q = 2) (y : ℝ) :
    ∑ k ∈ range (3 * m),
        Q.shadowCoeff (6 * m - 2 - 2 * k) * (1 - 3 * y) ^ (2 * k + 1) *
          (1 + y) ^ (6 * m - 2 - 2 * k) =
      (2 : ℝ) ^ (6 * m - 2) * (2 * Q.weightEnumerator 1 y - Q.dualWeightEnumerator 1 y) := by
  have h2n_ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  -- Evaluate `Sh(1 - 3y, 1 + y)`
  have hplus : Q.shadowEnumerator (1 - 3 * y) (1 + y) =
      2 * (2 : ℝ) ^ Fintype.card ι * Q.weightEnumerator 1 y := by
    have h := Q.shadow_macWilliams_enumerator (1 - 3 * y) (1 + y)
    rw [hK, show (1 - 3 * y) + 3 * (1 + y) = 4 * 1 by ring,
      show (1 + y) - (1 - 3 * y) = 4 * y by ring, Q.weightEnumerator_smul 4 1 y] at h
    have h4 : (4 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
      rw [← mul_pow]; norm_num
    rw [h4] at h
    apply mul_left_cancel₀ h2n_ne
    linear_combination h
  -- Evaluate `Sh(1 - 3y, -(1 + y))`
  have hminus : Q.shadowEnumerator (1 - 3 * y) (-(1 + y)) =
      -((2 : ℝ) ^ Fintype.card ι * Q.dualWeightEnumerator 1 y) := by
    have h := Q.shadow_macWilliams_enumerator (1 - 3 * y) (-(1 + y))
    have hB := Q.macWilliams_enumerator 1 y
    rw [hK] at h hB
    rw [show (1 - 3 * y) + 3 * -(1 + y) = (-2) * (1 + 3 * y) by ring,
      show -(1 + y) - (1 - 3 * y) = (-2) * (1 - y) by ring,
      Q.weightEnumerator_smul (-2) (1 + 3 * y) (1 - y)] at h
    have hodd : Odd (Fintype.card ι) := by
      rw [hn]; exact ⟨3 * m - 1, by omega⟩
    rw [show (-2 : ℝ) = -1 * 2 by ring, mul_pow, Odd.neg_one_pow hodd] at h
    apply mul_left_cancel₀ h2n_ne
    linear_combination h + (2 : ℝ) ^ Fintype.card ι * hB
  -- Add the two evaluations: odd terms in `Sh` cancel and even terms double
  have hsum : Q.shadowEnumerator (1 - 3 * y) (1 + y) +
      Q.shadowEnumerator (1 - 3 * y) (-(1 + y)) =
      2 * ∑ k ∈ range (3 * m),
        Q.shadowCoeff (6 * m - 2 - 2 * k) * (1 - 3 * y) ^ (2 * k + 1) *
          (1 + y) ^ (6 * m - 2 - 2 * k) := by
    rw [QCode.shadowEnumerator, QCode.shadowEnumerator, ← sum_add_distrib, hn,
      show 6 * m - 1 + 1 = 2 * (3 * m) by omega, sum_range_two_mul]
    have hpair : ∀ r ∈ range (3 * m),
        (Q.shadowCoeff (2 * r) * (1 - 3 * y) ^ (6 * m - 1 - 2 * r) * (1 + y) ^ (2 * r) +
          Q.shadowCoeff (2 * r) * (1 - 3 * y) ^ (6 * m - 1 - 2 * r) * (-(1 + y)) ^ (2 * r)) +
        (Q.shadowCoeff (2 * r + 1) * (1 - 3 * y) ^ (6 * m - 1 - (2 * r + 1)) *
            (1 + y) ^ (2 * r + 1) +
          Q.shadowCoeff (2 * r + 1) * (1 - 3 * y) ^ (6 * m - 1 - (2 * r + 1)) *
            (-(1 + y)) ^ (2 * r + 1)) =
        2 * (Q.shadowCoeff (2 * r) * (1 - 3 * y) ^ (6 * m - 1 - 2 * r) * (1 + y) ^ (2 * r)) := by
      intro r _
      rw [Even.neg_pow ⟨r, by ring⟩, Odd.neg_pow ⟨r, rfl⟩]
      ring
    rw [sum_congr rfl hpair, ← mul_sum]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < 3 * m := mem_range.1 hk
    rw [show 2 * (3 * m - 1 - k) = 6 * m - 2 - 2 * k by omega,
      show 6 * m - 1 - (6 * m - 2 - 2 * k) = 2 * k + 1 by omega]
  have h2pow : (2 : ℝ) ^ Fintype.card ι = 2 * (2 : ℝ) ^ (6 * m - 2) := by
    rw [hn, show 6 * m - 1 = (6 * m - 2) + 1 by omega, pow_succ]; ring
  rw [h2pow] at hplus hminus
  linarith

/-- Lift `shadow_even_eval_eq` from real evaluations to `ℝ⟦X⟧`. -/
theorem shadow_even_powerSeries_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))
    (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hK : finrank ℂ Q = 2) :
    ∑ k ∈ range (3 * m),
        C (Q.shadowCoeff (6 * m - 2 - 2 * k)) * (1 - C 3 * X) ^ (2 * k + 1) *
          d1p ^ (6 * m - 2 - 2 * k) =
      C ((2 : ℝ) ^ (6 * m - 2)) *
        ∑ j ∈ range (6 * m), C (2 * Q.weightCoeff j - Q.dualWeightCoeff j) * X ^ j := by
  let PL : Polynomial ℝ :=
    ∑ k ∈ range (3 * m),
      Polynomial.C (Q.shadowCoeff (6 * m - 2 - 2 * k)) *
        (1 - Polynomial.C 3 * Polynomial.X) ^ (2 * k + 1) *
        (1 + Polynomial.X) ^ (6 * m - 2 - 2 * k)
  let PR : Polynomial ℝ :=
    Polynomial.C ((2 : ℝ) ^ (6 * m - 2)) *
      ∑ j ∈ range (6 * m),
        Polynomial.C (2 * Q.weightCoeff j - Q.dualWeightCoeff j) * Polynomial.X ^ j
  have hpoly : PL = PR := by
    apply Polynomial.funext
    intro y
    have hL : PL.eval y = ∑ k ∈ range (3 * m),
        Q.shadowCoeff (6 * m - 2 - 2 * k) * (1 - 3 * y) ^ (2 * k + 1) *
          (1 + y) ^ (6 * m - 2 - 2 * k) := by
      change (Polynomial.evalRingHom y) PL = _
      simp [PL]
    have hR : PR.eval y = (2 : ℝ) ^ (6 * m - 2) *
        (2 * Q.weightEnumerator 1 y - Q.dualWeightEnumerator 1 y) := by
      rw [QCode.weightEnumerator_one_left, QCode.dualWeightEnumerator_one_left, hn,
        show 6 * m - 1 + 1 = 6 * m by omega]
      change (Polynomial.evalRingHom y) PR = _
      simp only [PR, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      congr 1
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hL, hR]
    exact shadow_even_eval_eq Q m hm hn hK y
  have hps := congrArg Polynomial.coeToPowerSeries.ringHom hpoly
  simp only [PL, PR, map_sum, map_mul, map_pow, map_sub, map_add, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hps
  simpa only [d1p, map_pow, map_sub, map_mul, map_ofNat] using hps

/-! ### Part 4: The squeeze inequality forcing purity and evenness -/

/-- `∑_k Sh_{6m−2−2k} · (-1)^r C(k, r)` expressed via `coeff r` of the RHS power series. -/
theorem sum_shadowCoeff_choose_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))
    (m r : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hK : finrank ℂ Q = 2) :
    ∑ k ∈ range (3 * m),
        Q.shadowCoeff (6 * m - 2 - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) =
      ((8 : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ (6 * m - 2) *
        coeff r ((∑ j ∈ range (6 * m), C (2 * Q.weightCoeff j - Q.dualWeightCoeff j) * X ^ j) *
          (w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
  set K : ℝ⟦X⟧ := w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1)
  have hterm : ∀ k ∈ range (3 * m),
      Q.shadowCoeff (6 * m - 2 - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) =
        ((8 : ℝ) ^ r)⁻¹ * coeff r ((C (Q.shadowCoeff (6 * m - 2 - 2 * k)) *
          (1 - C 3 * X) ^ (2 * k + 1) * d1p ^ (6 * m - 2 - 2 * k)) * K) := by
    intro k hk
    rw [choose_eq_coeff_subst m k r hm (by have := mem_range.1 hk; omega)]
    rw [show (C (Q.shadowCoeff (6 * m - 2 - 2 * k)) * (1 - C 3 * X) ^ (2 * k + 1) *
        d1p ^ (6 * m - 2 - 2 * k)) * K =
      C (Q.shadowCoeff (6 * m - 2 - 2 * k)) *
        (((1 - C 3 * X) ^ (2 * k + 1) * d1p ^ (6 * m - 2 - 2 * k)) * K) by ring, coeff_C_mul]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, ← map_sum, ← sum_mul, shadow_even_powerSeries_eq Q m hm hn hK]
  rw [mul_assoc (C ((2 : ℝ) ^ (6 * m - 2))), coeff_C_mul, mul_assoc]

/-- Coefficient of `X^r` in `(∑_{j < N} C (a j) * X^j) * F` when `r < N` and `a j = b j` for
`j ≤ r`. -/
private theorem coeff_sum_C_mul_X_pow_mul {N r : ℕ} (hr : r < N) (a b : ℕ → ℝ)
    (hab : ∀ j ≤ r, a j = b j) (F : ℝ⟦X⟧) :
    coeff r ((∑ j ∈ range N, C (a j) * X ^ j) * F) =
      ∑ j ∈ range (r + 1), b j * coeff (r - j) F := by
  rw [sum_mul, map_sum]
  have h1 : ∀ j ∈ range N, coeff r (C (a j) * X ^ j * F) =
      if j ≤ r then a j * coeff (r - j) F else 0 := by
    intro j _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> ring
  rw [sum_congr rfl h1, ← sum_filter]
  have hfilt : (range N).filter (· ≤ r) = range (r + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hfilt]
  exact sum_congr rfl fun j hj => by rw [hab j (Nat.lt_succ_iff.1 (mem_range.1 hj))]

/-- `Sh_0 ≤ 1` for every `((n, 2))` code, with `2ⁿ (1 − Sh_0) = 4 ∑_{i odd} A_i`. -/
theorem two_pow_mul_one_sub_shadowCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QCode (ι → F2)) (hQ : Q ≠ ⊥) (hK : finrank ℂ Q = 2) :
    (2 : ℝ) ^ Fintype.card ι * (1 - Q.shadowCoeff 0) =
      2 * ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i := by
  have hB := Q.macWilliams 0
  have hS := Q.shadow_macWilliams 0
  rw [Q.dualWeightCoeff_zero hQ, mul_one, hK] at hB
  rw [hK] at hS
  have hk0 : ∀ i, (krawtchouk 3 (Fintype.card ι) 0 i : ℝ) = 1 := fun i => by
    simp [krawtchouk]
  simp_rw [hk0, mul_one] at hB hS
  have hsub : ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i =
      (∑ i ∈ range (Fintype.card ι + 1), Q.weightCoeff i) -
        ∑ i ∈ range (Fintype.card ι + 1), (-1 : ℝ) ^ i * Q.weightCoeff i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsub]
  push_cast at hB hS
  linear_combination hB - hS

theorem shadowCoeff_zero_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QCode (ι → F2)) (hQ : Q ≠ ⊥) (hK : finrank ℂ Q = 2) :
    Q.shadowCoeff 0 ≤ 1 := by
  have h := two_pow_mul_one_sub_shadowCoeff_zero Q hQ hK
  have hnonneg : 0 ≤ ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i := by
    refine sum_nonneg fun i _ => mul_nonneg ?_ (Q.weightCoeff_nonneg i)
    rcases Nat.even_or_odd i with hi | hi
    · rw [Even.neg_one_pow hi]; norm_num
    · rw [Odd.neg_one_pow hi]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  nlinarith

/-- Binomial combination on the LHS:
`2m · C(k, 2m) − (m − 1) · C(k, 2m − 1) = (k − (3m − 2)) · C(k, 2m − 1)`. -/
private theorem lhs_weight_eq (m k : ℕ) (hm : 1 ≤ m) :
    (2 * m : ℝ) * (k.choose (2 * m) : ℝ) - ((m : ℝ) - 1) * (k.choose (2 * m - 1) : ℝ) =
      ((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ) := by
  by_cases hk : 2 * m - 1 ≤ k
  · have hN := Nat.choose_succ_right_eq k (2 * m - 1)
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at hN
    have hR : ((k.choose (2 * m) : ℝ) * (2 * m : ℝ)) =
        (k.choose (2 * m - 1) : ℝ) * ((k - (2 * m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    rw [Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ 2 * m by omega)] at hR
    push_cast at hR
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * m),
      Nat.choose_eq_zero_of_lt (by omega : k < 2 * m - 1)]
    simp

/-- **Master squeeze identity** for any `((6m − 1, 2, 2m + 1))` qubit quantum code `Q`:
`∑_{k=0}^{3m−1} Sh_{6m−2−2k} (k − (3m − 2)) C(k, 2m − 1) = ∑_{j=0}^{2m} A_j · rhsWeight m j`. -/
theorem master_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))
    (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hK : finrank ℂ Q = 2)
    (hd : QCode.DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) :
    ∑ k ∈ range (3 * m),
        Q.shadowCoeff (6 * m - 2 - 2 * k) * (((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ)) =
      ∑ j ∈ range (2 * m + 1), Q.weightCoeff j * rhsWeight m j := by
  have hKL : ∀ j ≤ 2 * m, 2 * Q.weightCoeff j - Q.dualWeightCoeff j = Q.weightCoeff j := by
    intro j hj
    rw [hd.weightCoeff_eq (by omega)]
    ring
  -- Equation at `r = 2m`
  have h2m := sum_shadowCoeff_choose_eq Q m (2 * m) hm hn hK
  rw [kernel_even m hm, coeff_sum_C_mul_X_pow_mul (by omega) _ Q.weightCoeff hKL] at h2m
  have h2m_const : ((8 : ℝ) ^ (2 * m))⁻¹ * (2 : ℝ) ^ (6 * m - 2) = 1 / 4 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul,
      show 3 * (2 * m) = (6 * m - 2) + 2 by omega, pow_add, mul_inv,
      mul_comm ((2 : ℝ) ^ (6 * m - 2))⁻¹ ((2 : ℝ) ^ 2)⁻¹,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    norm_num
  have h2m_sign : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
  simp_rw [h2m_sign, one_mul, h2m_const] at h2m
  -- Equation at `r = 2m - 1`
  have h2m1 := sum_shadowCoeff_choose_eq Q m (2 * m - 1) hm hn hK
  rw [kernel_odd m hm, coeff_sum_C_mul_X_pow_mul (by omega) _ Q.weightCoeff
    (fun j hj => hKL j (by omega))] at h2m1
  have h2m1_const : ((8 : ℝ) ^ (2 * m - 1))⁻¹ * (2 : ℝ) ^ (6 * m - 2) = 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul,
      show 3 * (2 * m - 1) = 6 * m - 3 by omega,
      show 6 * m - 2 = (6 * m - 3) + 1 by omega, pow_succ, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  have h2m1_sign : (-1 : ℝ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
  simp_rw [h2m1_sign, h2m1_const] at h2m1
  -- Form `2m * h2m + (m - 1) * h2m1`
  have hL : ∑ k ∈ range (3 * m),
      Q.shadowCoeff (6 * m - 2 - 2 * k) *
        (((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ)) =
      (2 * m : ℝ) * (∑ k ∈ range (3 * m),
          Q.shadowCoeff (6 * m - 2 - 2 * k) * (k.choose (2 * m) : ℝ)) +
        ((m : ℝ) - 1) * (∑ k ∈ range (3 * m),
          Q.shadowCoeff (6 * m - 2 - 2 * k) * (-1 * (k.choose (2 * m - 1) : ℝ))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hw := lhs_weight_eq m k hm
    linear_combination Q.shadowCoeff (6 * m - 2 - 2 * k) * hw.symm
  have hR : ∑ j ∈ range (2 * m + 1), Q.weightCoeff j * rhsWeight m j =
      (2 * m : ℝ) * ((1 / 4 : ℝ) * ∑ j ∈ range (2 * m + 1),
          Q.weightCoeff j * coeff (2 * m - j) ((1 + C 2 * X + X ^ 2) * E (2 * m))) +
        ((m : ℝ) - 1) * (2 * ∑ j ∈ range (2 * m - 1 + 1),
          Q.weightCoeff j * coeff (2 * m - 1 - j) ((1 - X) * E (2 * m))) := by
    simp only [rhsWeight, mul_add, sum_add_distrib]
    congr 1
    · rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · rw [show 2 * m - 1 + 1 = 2 * m by omega, sum_range_succ, ite_eq_right (by omega),
        mul_zero, mul_zero, add_zero, mul_sum, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (by have := mem_range.1 hj; omega)]; ring
  rw [hL, hR, h2m, h2m1]

end RainsEvenSubcode

/-! ### Part 5: Main theorems for general quantum codes (`QCode`) -/

namespace QCode

open RainsEvenSubcode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **Rains' "Moreover", exact dimension `K = 2`, for every `m ≥ 1`** (E. M. Rains,
*Quantum shadow enumerators*, quant-ph/9611001, Theorem 15): any `((6m − 1, K, 2m + 1))` qubit
quantum code with `K ≥ 2` has `K = 2` (impure and nonadditive codes included). -/
theorem finrank_eq_two_of_card_eq_six_mul_sub_one (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) :
    finrank ℂ Q = 2 := by
  by_contra hne
  exact Q.not_distGE_of_card_eq_six_mul_sub_one m hm hn (by omega) hd

/-- **Rains' "Moreover" — purity, evenness, and `Sh = B` for every `m ≥ 1` and every qubit code**
(E. M. Rains, *Quantum shadow enumerators*, quant-ph/9611001, Theorem 15): any
`((6m − 1, K, 2m + 1))` qubit quantum code with `K ≥ 2` (impure and nonadditive included) has
`K = 2`, is **pure** (`A_j = B_j = 0` for `0 < j < 2m + 1`), is **even** (`A_i = 0` for every
odd `i`), and satisfies `Sh_j = B_j` for every `j`. -/
theorem isPure_and_even_of_card_eq_six_mul_sub_one (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) :
    finrank ℂ Q = 2 ∧
      Q.IsPure (2 * m + 1) ∧
      (∀ i, Odd i → Q.weightCoeff i = 0) ∧
      (∀ j, Q.shadowCoeff j = Q.dualWeightCoeff j) := by
  have hK2 : finrank ℂ Q = 2 := Q.finrank_eq_two_of_card_eq_six_mul_sub_one m hm hn hK hd
  have hQ : Q ≠ ⊥ := by
    rintro rfl; rw [finrank_bot] at hK2; omega
  have hmaster := master_identity Q m hm hn hK2 hd
  set C0 : ℝ := ((3 * m - 1).choose (2 * m - 1) : ℝ)
  have hC0_pos : 0 < C0 := by
    change (0 : ℝ) < ((3 * m - 1).choose (2 * m - 1) : ℝ)
    exact_mod_cast Nat.choose_pos (show 2 * m - 1 ≤ 3 * m - 1 by omega)
  -- Upper bound on LHS: `≤ C0 * Sh_0 ≤ C0`
  have hLHS_split : ∑ k ∈ range (3 * m),
      Q.shadowCoeff (6 * m - 2 - 2 * k) * (((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ)) =
      (∑ k ∈ range (3 * m - 1),
        Q.shadowCoeff (6 * m - 2 - 2 * k) *
          (((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ))) +
      C0 * Q.shadowCoeff 0 := by
    rw [show 3 * m = (3 * m - 1) + 1 by omega, sum_range_succ,
      show 6 * m - 2 - 2 * (3 * m - 1) = 0 by omega]
    congr 1
    rw [Nat.cast_sub (show 1 ≤ 3 * m by omega)]; push_cast; simp only [C0]; ring
  have hLHS_rest_nonpos : ∑ k ∈ range (3 * m - 1),
      Q.shadowCoeff (6 * m - 2 - 2 * k) *
        (((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ)) ≤ 0 := by
    refine sum_nonpos fun k hk => ?_
    have hk_le : k ≤ 3 * m - 2 := by have := mem_range.1 hk; omega
    have hcoeff_nonpos : ((k : ℝ) - (3 * m - 2)) * (k.choose (2 * m - 1) : ℝ) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
      have : (k : ℝ) ≤ (3 * m - 2 : ℕ) := by exact_mod_cast hk_le
      rw [Nat.cast_sub (show 2 ≤ 3 * m by omega)] at this
      push_cast at this; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Q.shadowCoeff_nonneg _) hcoeff_nonpos
  have hS0_le : Q.shadowCoeff 0 ≤ 1 := shadowCoeff_zero_le_one Q hQ hK2
  -- Lower bound on RHS: `= C0 + ∑_{j=1}^{2m} A_j * rhsWeight m j ≥ C0`
  have hRHS_split : ∑ j ∈ range (2 * m + 1), Q.weightCoeff j * rhsWeight m j =
      C0 + ∑ j ∈ range (2 * m), Q.weightCoeff (j + 1) * rhsWeight m (j + 1) := by
    rw [sum_range_succ', Q.weightCoeff_zero hQ, one_mul, rhsWeight_zero m hm, add_comm]
  have hRHS_rest_nonneg :
      0 ≤ ∑ j ∈ range (2 * m), Q.weightCoeff (j + 1) * rhsWeight m (j + 1) := by
    refine sum_nonneg fun j hj => mul_nonneg (Q.weightCoeff_nonneg _)
      (rhsWeight_pos m (j + 1) hm (by omega) (by have := mem_range.1 hj; omega)).le
  -- Squeeze forces both `Sh_0 = 1` and `∑_{j=1}^{2m} A_j * rhsWeight m j = 0`
  rw [hLHS_split, hRHS_split] at hmaster
  have hS0_eq : Q.shadowCoeff 0 = 1 := by nlinarith
  have hRHS_zero : ∑ j ∈ range (2 * m), Q.weightCoeff (j + 1) * rhsWeight m (j + 1) = 0 := by
    nlinarith
  -- Purity: `A_j = B_j = 0` for `0 < j < 2m + 1`
  have hpure : Q.IsPure (2 * m + 1) := by
    intro j hj0 hjd
    have hmem : j - 1 ∈ range (2 * m) := mem_range.2 (by omega)
    have hterm0 : Q.weightCoeff (j - 1 + 1) * rhsWeight m (j - 1 + 1) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (Q.weightCoeff_nonneg _)
        (rhsWeight_pos m (i + 1) hm (by omega) (by have := mem_range.1 hi; omega)).le).1
        hRHS_zero (j - 1) hmem
    rw [show j - 1 + 1 = j by omega] at hterm0
    have hAj : Q.weightCoeff j = 0 :=
      (mul_eq_zero.1 hterm0).resolve_right (rhsWeight_pos m j hm hj0 (by omega)).ne'
    exact ⟨hAj, by rw [← hd.weightCoeff_eq hjd, hAj]⟩
  -- Evenness: `A_i = 0` for every odd `i`
  have heven : ∀ i, Odd i → Q.weightCoeff i = 0 := by
    intro i hi
    by_cases hile : i ≤ Fintype.card ι
    · have hsum0 : ∑ r ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ r) * Q.weightCoeff r = 0 := by
        have h := two_pow_mul_one_sub_shadowCoeff_zero Q hQ hK2
        rw [hS0_eq, sub_self, mul_zero] at h
        linarith
      have hterm0 : (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i = 0 :=
        (sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (by
          rcases Nat.even_or_odd r with hr | hr
          · rw [Even.neg_one_pow hr]; norm_num
          · rw [Odd.neg_one_pow hr]; norm_num) (Q.weightCoeff_nonneg r)).1
          hsum0 i (mem_range.2 (Nat.lt_succ_of_le hile))
      rw [Odd.neg_one_pow hi] at hterm0
      linarith
    · exact Q.weightCoeff_eq_zero_of_card_lt (by omega)
  -- Shadow equals dual: `Sh_j = B_j`
  have hSB : ∀ j, Q.shadowCoeff j = Q.dualWeightCoeff j := by
    intro j
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℝ) ≠ 0))
    rw [Q.shadow_macWilliams j, Q.macWilliams j]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd i with hi | hi
    · rw [Even.neg_one_pow hi, one_mul]
    · rw [heven i hi, mul_zero, zero_mul]
  exact ⟨hK2, hpure, heven, hSB⟩

/-- Every `((6m − 1, K ≥ 2, 2m + 1))` qubit quantum code is pure (Rains, quant-ph/9611001,
Theorem 15). -/
theorem isPure_of_card_eq_six_mul_sub_one (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) :
    Q.IsPure (2 * m + 1) :=
  (Q.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn hK hd).2.1

/-- Every `((6m − 1, K ≥ 2, 2m + 1))` qubit quantum code has an even weight enumerator:
`A_i = 0` for every odd `i` (Rains, quant-ph/9611001, Theorem 15). -/
theorem weightCoeff_eq_zero_of_odd_of_card_eq_six_mul_sub_one (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) {i : ℕ} (hi : Odd i) :
    Q.weightCoeff i = 0 :=
  (Q.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn hK hd).2.2.1 i hi

/-- For every `((6m − 1, K ≥ 2, 2m + 1))` qubit quantum code, the shadow enumerator equals the
dual weight enumerator: `Sh_j = B_j` (Rains, quant-ph/9611001, Theorem 15). -/
theorem shadowCoeff_eq_dualWeightCoeff_of_card_eq_six_mul_sub_one (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) (j : ℕ) :
    Q.shadowCoeff j = Q.dualWeightCoeff j :=
  (Q.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn hK hd).2.2.2 j

/-- An upper-triangular binomial system `∑_{k < N} f k * C(k, r) = 0` (`r < N`) has only the
zero solution. -/
private theorem eq_zero_of_sum_choose_eq_zero {N : ℕ} (f : ℕ → ℝ)
    (h : ∀ r < N, ∑ k ∈ range N, f k * (k.choose r : ℝ) = 0) :
    ∀ k < N, f k = 0 := by
  suffices hdown : ∀ d < N, f (N - 1 - d) = 0 by
    intro k hk
    simpa [show N - 1 - (N - 1 - k) = k by omega] using hdown (N - 1 - k) (by omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hsum := h (N - 1 - d) (by omega)
    rw [Finset.sum_eq_single (N - 1 - d)] at hsum
    · simpa [Nat.choose_self] using hsum
    · intro k hk hne
      have hkN : k < N := mem_range.1 hk
      by_cases hlt : k < N - 1 - d
      · rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · have hgt : N - 1 - d < k := by omega
        have hk0 : f k = 0 := by
          simpa [show N - 1 - (N - 1 - k) = k by omega] using
            ih (N - 1 - k) (by omega) (by omega)
        rw [hk0, zero_mul]
    · intro hnot
      exact absurd (mem_range.2 (by omega)) hnot

/-- **Uniqueness of the extremal weight enumerators for every `m ≥ 1`** (Rains, quant-ph/9611001,
Theorem 15): any two `((6m − 1, K ≥ 2, 2m + 1))` qubit quantum codes `Q₁`, `Q₂` (impure and
nonadditive included, on possibly different qubit index types of size `6m − 1`) have the exact
same weight enumerator `A_j`, dual weight enumerator `B_j`, and shadow enumerator `Sh_j` for
every `j`. -/
theorem enumerators_eq_of_card_eq_six_mul_sub_one {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Q₁ : QCode (ι₁ → F2)) (Q₂ : QCode (ι₂ → F2)) (m : ℕ) (hm : 1 ≤ m)
    (hn₁ : Fintype.card ι₁ = 6 * m - 1) (hn₂ : Fintype.card ι₂ = 6 * m - 1)
    (hK₁ : 2 ≤ finrank ℂ Q₁) (hK₂ : 2 ≤ finrank ℂ Q₂)
    (hd₁ : DistGE (X := fun _ : ι₁ => F2) Q₁ (2 * m + 1))
    (hd₂ : DistGE (X := fun _ : ι₂ => F2) Q₂ (2 * m + 1)) :
    (∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j) ∧
      (∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j) ∧
      (∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j) := by
  obtain ⟨hdim₁, hpure₁, heven₁, hSB₁⟩ :=
    Q₁.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn₁ hK₁ hd₁
  obtain ⟨hdim₂, hpure₂, heven₂, hSB₂⟩ :=
    Q₂.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn₂ hK₂ hd₂
  have hQ₁ : Q₁ ≠ ⊥ := by rintro rfl; rw [finrank_bot] at hdim₁; omega
  have hQ₂ : Q₂ ≠ ⊥ := by rintro rfl; rw [finrank_bot] at hdim₂; omega
  have hAlow : ∀ j ≤ 2 * m, Q₁.weightCoeff j = Q₂.weightCoeff j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Q₁.weightCoeff_zero hQ₁, Q₂.weightCoeff_zero hQ₂]
    · rw [(hpure₁ j hj0 (by omega)).1, (hpure₂ j hj0 (by omega)).1]
  have hBlow : ∀ j ≤ 2 * m, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j := by
    intro j hj
    rw [← hd₁.weightCoeff_eq (by omega), ← hd₂.weightCoeff_eq (by omega), hAlow j hj]
  have hSlow : ∀ j ≤ 2 * m, Q₁.shadowCoeff j = Q₂.shadowCoeff j := by
    intro j hj; rw [hSB₁ j, hSB₂ j, hBlow j hj]
  -- Step 1: the even-indexed shadow differences `ΔS (6m - 2 - 2k)` vanish for all `k < 3m`
  let ΔS : ℕ → ℝ := fun k =>
    Q₁.shadowCoeff (6 * m - 2 - 2 * k) - Q₂.shadowCoeff (6 * m - 2 - 2 * k)
  have hΔS_hi : ∀ k, 2 * m - 1 ≤ k → k < 3 * m → ΔS k = 0 := by
    intro k hk1 hk2
    dsimp [ΔS]
    rw [hSlow (6 * m - 2 - 2 * k) (by omega), sub_self]
  have hΔS_sys : ∀ r < 2 * m - 1, ∑ k ∈ range (2 * m - 1), ΔS k * (k.choose r : ℝ) = 0 := by
    intro r hr
    have h1 := sum_shadowCoeff_choose_eq Q₁ m r hm hn₁ hdim₁
    have h2 := sum_shadowCoeff_choose_eq Q₂ m r hm hn₂ hdim₂
    -- RHS coefficients match for all `j ≤ r ≤ 2m`, so `coeff r` of both RHS series are equal
    have hR1 : coeff r ((∑ j ∈ range (6 * m),
          C (2 * Q₁.weightCoeff j - Q₁.dualWeightCoeff j) * X ^ j) *
          (w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) =
        coeff r ((∑ j ∈ range (6 * m),
          C (2 * Q₂.weightCoeff j - Q₂.dualWeightCoeff j) * X ^ j) *
          (w1p ^ (6 * m - 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
      rw [sum_mul, sum_mul, map_sum, map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hjr
      · rw [hAlow j (by omega), hBlow j (by omega)]
      · ring
    have hLHS_eq : ∑ k ∈ range (3 * m),
          ΔS k * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) = 0 := by
      have hsub : ∑ k ∈ range (3 * m), ΔS k * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) =
          (∑ k ∈ range (3 * m),
            Q₁.shadowCoeff (6 * m - 2 - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ))) -
          (∑ k ∈ range (3 * m),
            Q₂.shadowCoeff (6 * m - 2 - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ))) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by dsimp [ΔS]; ring
      rw [hsub, h1, h2, hR1, sub_self]
    have hsign_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hsplit : ∑ k ∈ range (3 * m), ΔS k * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) =
        (-1 : ℝ) ^ r * ∑ k ∈ range (2 * m - 1), ΔS k * (k.choose r : ℝ) := by
      rw [mul_sum, ← Finset.sum_subset (Finset.range_mono (show 2 * m - 1 ≤ 3 * m by omega))]
      · exact sum_congr rfl fun _ _ => by ring
      · intro k hk1 hk2
        rw [mem_range] at hk1 hk2
        rw [hΔS_hi k (by omega) hk1, zero_mul]
    rw [hsplit] at hLHS_eq
    exact (mul_eq_zero.1 hLHS_eq).resolve_left hsign_ne
  have hΔS_all : ∀ k < 3 * m, ΔS k = 0 := by
    intro k hk
    by_cases hk1 : k < 2 * m - 1
    · exact eq_zero_of_sum_choose_eq_zero ΔS hΔS_sys k hk1
    · exact hΔS_hi k (by omega) hk
  -- Step 2: LHS of `shadow_even_powerSeries_eq` matches, so `2 A_j - B_j` matches for all `j < 6m`
  have hps1 := shadow_even_powerSeries_eq Q₁ m hm hn₁ hdim₁
  have hps2 := shadow_even_powerSeries_eq Q₂ m hm hn₂ hdim₂
  have hpsL : ∑ k ∈ range (3 * m),
        C (Q₁.shadowCoeff (6 * m - 2 - 2 * k)) * (1 - C 3 * X) ^ (2 * k + 1) *
          d1p ^ (6 * m - 2 - 2 * k) =
      ∑ k ∈ range (3 * m),
        C (Q₂.shadowCoeff (6 * m - 2 - 2 * k)) * (1 - C 3 * X) ^ (2 * k + 1) *
          d1p ^ (6 * m - 2 - 2 * k) := by
    refine sum_congr rfl fun k hk => ?_
    have heq : Q₁.shadowCoeff (6 * m - 2 - 2 * k) = Q₂.shadowCoeff (6 * m - 2 - 2 * k) :=
      sub_eq_zero.1 (hΔS_all k (mem_range.1 hk))
    rw [heq]
  have hpsR := hps1.symm.trans (hpsL.trans hps2)
  have h2AB : ∀ j < 6 * m,
      2 * Q₁.weightCoeff j - Q₁.dualWeightCoeff j =
      2 * Q₂.weightCoeff j - Q₂.dualWeightCoeff j := by
    intro j hj
    have hc := congrArg (coeff j) hpsR
    simp only [coeff_C_mul, map_sum, coeff_X_pow, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_range, hj, ↓reduceIte] at hc
    exact mul_left_cancel₀ (pow_ne_zero (6 * m - 2) two_ne_zero) hc
  -- Step 3: `A_j` matches for every `j`, hence `B_j` and `Sh_j` match via MacWilliams
  have hAeq : ∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j := by
    intro j
    by_cases hj : j < 6 * m
    · rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
      · have hk : 3 * m - 1 - r < 3 * m := by omega
        have hS2r : Q₁.shadowCoeff (2 * r) = Q₂.shadowCoeff (2 * r) := by
          have := sub_eq_zero.1 (hΔS_all (3 * m - 1 - r) hk)
          rwa [show 6 * m - 2 - 2 * (3 * m - 1 - r) = 2 * r by omega] at this
        have hB2r : Q₁.dualWeightCoeff (2 * r) = Q₂.dualWeightCoeff (2 * r) := by
          rw [← hSB₁, ← hSB₂, hS2r]
        have hdiff := h2AB (2 * r) hj
        linarith
      · rw [heven₁ (2 * r + 1) ⟨r, rfl⟩, heven₂ (2 * r + 1) ⟨r, rfl⟩]
    · rw [Q₁.weightCoeff_eq_zero_of_card_lt (by omega),
        Q₂.weightCoeff_eq_zero_of_card_lt (by omega)]
  have hBeq : ∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j := by
    intro j
    have h1 := Q₁.macWilliams j
    have h2 := Q₂.macWilliams j
    rw [hn₁, hdim₁] at h1
    rw [hn₂, hdim₂] at h2
    simp_rw [hAeq] at h1
    exact mul_left_cancel₀ (pow_ne_zero (6 * m - 1) two_ne_zero) (h1.trans h2.symm)
  have hSeq : ∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j := fun j => by
    rw [hSB₁ j, hSB₂ j, hBeq j]
  exact ⟨hAeq, hBeq, hSeq⟩

end QCode

/-! ### Part 6: Stabilizer even-subcode structural theorem (Rains Theorem 15, "Moreover") -/

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any even, pure `[[n, 1, d]]` qubit stabilizer code `S` is the even-weight subcode of a
self-dual `[[n, 0, d]]` stabilizer code `C`, preserving all Pauli phases. -/
theorem exists_selfDual_evenSubcode_of_even_pure (S : StabCode ι) {d : ℕ}
    (hk1 : S.numLogical = 1) (hd : S.DistGE d) (hevenHat : ∀ v ∈ S.hat, Even (Symp.weight v))
    (hpureHat : ∀ v ∈ S.hat, v ≠ 0 → d ≤ Symp.weight v) :
    ∃ C : StabCode ι,
      C.numLogical = 0 ∧
      Symp.IsSelfDual C.hat ∧
      C.codeSpace.IsPure d ∧
      (∀ v ∈ C.hat, v ≠ 0 → d ≤ Symp.weight v) ∧
      (∀ P : Pauli ι, P ∈ S ↔ P ∈ C ∧ Even P.weight) ∧
      (∀ v : Symp ι F2, v ∈ S.hat ↔ v ∈ C.hat ∧ Even (Symp.weight v)) := by
  have hevenS : ∀ P ∈ S, Even P.weight := fun P hP => hevenHat P.toSymp (toSymp_mem_hat hP)
  -- Find an odd-weight vector `x ∈ Symp.dual S.hat` (automatically `x ∉ S.hat`)
  have hnotIso : ¬ Symp.IsIsotropic (Symp.dual S.hat) := by
    intro hiso
    have hle : Symp.dual S.hat ≤ S.hat := by
      have h := Symp.isIsotropic_iff_le_dual.1 hiso
      rwa [Symp.dual_dual] at h
    have hfr := Submodule.finrank_mono hle
    have hsum := Symp.finrank_add_finrank_dual S.hat
    have hrank := S.rank_add_numLogical
    rw [rank] at hrank
    omega
  rw [Symp.isIsotropic_iff] at hnotIso
  push Not at hnotIso
  obtain ⟨a, ha, b, hb, hab⟩ := hnotIso
  have hab1 : Symp.form a b = 1 := by
    have h01 : ∀ c : F2, c ≠ 0 → c = 1 := by decide
    exact h01 _ hab
  have hexOdd : ∃ x ∈ Symp.dual S.hat, Odd (Symp.weight x) := by
    by_cases ha1 : Symp.weightMod2 a = 1
    · exact ⟨a, ha, Symp.weightMod2_eq_one_iff_odd.1 ha1⟩
    · by_cases hb1 : Symp.weightMod2 b = 1
      · exact ⟨b, hb, Symp.weightMod2_eq_one_iff_odd.1 hb1⟩
      · have h0 : ∀ c : F2, c ≠ 1 → c = 0 := by decide
        refine ⟨a + b, Submodule.add_mem _ ha hb, Symp.weightMod2_eq_one_iff_odd.1 ?_⟩
        rw [Symp.weightMod2_add, h0 _ ha1, h0 _ hb1, hab1, zero_add, zero_add]
  obtain ⟨x, hxDual, hxOdd⟩ := hexOdd
  have hxNotMem : x ∉ S.hat := fun hx =>
    (Nat.not_odd_iff_even.2 (hevenHat x hx)) hxOdd
  -- Extend `S` by `P₀ = Pauli.herm x`
  let P₀ : Pauli ι := Pauli.herm x
  have hP₀_symp : P₀.toSymp = x := Pauli.toSymp_herm x
  have hP₀_sq : P₀ * P₀ = 1 := GenPauli.isHermitian_iff_mul_self.1 (Pauli.isHermitian_herm x)
  have hP₀_inv : P₀⁻¹ = P₀ := inv_eq_of_mul_eq_one_left hP₀_sq
  have hP₀_comm : ∀ g ∈ S, Commute P₀ g := fun g hg => by
    rw [Pauli.commute_iff, hP₀_symp, Symp.form_comm]
    exact (Symp.mem_dual.1 hxDual) g.toSymp (toSymp_mem_hat hg)
  let Csub : Subgroup (Pauli ι) :=
    { carrier := {h : Pauli ι | h ∈ S ∨ ∃ g ∈ S, h = g * P₀}
      one_mem' := Or.inl S.toSubgroup.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨g₁, hg₁, rfl⟩) (hb | ⟨g₂, hg₂, rfl⟩)
        · exact Or.inl (S.toSubgroup.mul_mem ha hb)
        · exact Or.inr ⟨a * g₂, S.toSubgroup.mul_mem ha hg₂, by rw [mul_assoc]⟩
        · exact Or.inr ⟨g₁ * b, S.toSubgroup.mul_mem hg₁ hb, by
            rw [mul_assoc, (hP₀_comm b hb).eq, ← mul_assoc]⟩
        · refine Or.inl ?_
          have hmul : g₁ * P₀ * (g₂ * P₀) = g₁ * g₂ := by
            calc g₁ * P₀ * (g₂ * P₀) = g₁ * (P₀ * g₂) * P₀ := by group
              _ = g₁ * (g₂ * P₀) * P₀ := by rw [(hP₀_comm g₂ hg₂).eq]
              _ = g₁ * g₂ * (P₀ * P₀) := by group
              _ = g₁ * g₂ := by rw [hP₀_sq, mul_one]
          rw [hmul]
          exact S.toSubgroup.mul_mem hg₁ hg₂
      inv_mem' := by
        rintro a (ha | ⟨g, hg, rfl⟩)
        · exact Or.inl (S.toSubgroup.inv_mem ha)
        · refine Or.inr ⟨g⁻¹, S.toSubgroup.inv_mem hg, ?_⟩
          rw [mul_inv_rev, hP₀_inv, (hP₀_comm g⁻¹ (S.toSubgroup.inv_mem hg)).eq] }
  have hneg1 : (-1 : Pauli ι) ∉ Csub := by
    rintro (h | ⟨g, hg, heq⟩)
    · exact S.neg_one_notMem' h
    · have h0 := congrArg GenPauli.toSymp heq
      have hneg1_symp : (-1 : Pauli ι).toSymp = 0 := by
        rw [GenPauli.toSymp_neg, GenPauli.toSymp_one]
      rw [hneg1_symp, GenPauli.toSymp_mul, hP₀_symp] at h0
      have hxg : x = g.toSymp := by
        have hadd : g.toSymp + x = 0 := h0.symm
        ext j
        have := congrFun hadd j
        simp only [Pi.add_apply, Pi.zero_apply] at this
        generalize g.toSymp j = u at this ⊢
        generalize x j = v at this ⊢
        revert u v this; decide
      exact hxNotMem (hxg ▸ toSymp_mem_hat hg)
  let C : StabCode ι := ⟨Csub, hneg1⟩
  have hmemC : ∀ P : Pauli ι, P ∈ C ↔ P ∈ S ∨ ∃ g ∈ S, P = g * P₀ := fun _ => Iff.rfl
  have hoddShift : ∀ g ∈ S, Odd (g * P₀).weight := by
    intro g hg
    apply Symp.weightMod2_eq_one_iff_odd.1
    rw [GenPauli.toSymp_mul, hP₀_symp, Symp.weightMod2_add,
      Symp.weightMod2_eq_zero_iff_even.2 (hevenS g hg),
      Symp.weightMod2_eq_one_iff_odd.2 hxOdd,
      (Symp.mem_dual.1 hxDual) g.toSymp (toSymp_mem_hat hg)]
    simp
  have hEvenSubP : ∀ P : Pauli ι, P ∈ S ↔ P ∈ C ∧ Even P.weight := by
    intro P
    constructor
    · intro hP; exact ⟨(hmemC P).2 (Or.inl hP), hevenS P hP⟩
    · rintro ⟨hPC, hPeven⟩
      rcases (hmemC P).1 hPC with hPS | ⟨g, hg, rfl⟩
      · exact hPS
      · exact absurd (hoddShift g hg) (Nat.not_odd_iff_even.2 hPeven)
  have hChat : C.hat = S.hat ⊔ (F2 ∙ x) := by
    ext v
    simp only [mem_hat, Submodule.mem_sup, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨P, hPC, rfl⟩
      rcases (hmemC P).1 hPC with hPS | ⟨g, hg, rfl⟩
      · exact ⟨P.toSymp, toSymp_mem_hat hPS, 0, ⟨0, zero_smul _ _⟩, add_zero _⟩
      · exact ⟨g.toSymp, toSymp_mem_hat hg, x, ⟨1, one_smul _ _⟩,
          by rw [GenPauli.toSymp_mul, hP₀_symp]⟩
    · rintro ⟨w, hw, y, ⟨c, rfl⟩, rfl⟩
      obtain ⟨g, hg, rfl⟩ := mem_hat.1 hw
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · exact ⟨g, (hmemC g).2 (Or.inl hg), by simp⟩
      · exact ⟨g * P₀, (hmemC _).2 (Or.inr ⟨g, hg, rfl⟩),
          by rw [GenPauli.toSymp_mul, hP₀_symp, one_smul]⟩
  have hEvenSubV : ∀ v : Symp ι F2, v ∈ S.hat ↔ v ∈ C.hat ∧ Even (Symp.weight v) := by
    intro v
    constructor
    · intro hv
      obtain ⟨P, hPS, rfl⟩ := mem_hat.1 hv
      exact ⟨toSymp_mem_hat ((hEvenSubP P).1 hPS).1, hevenS P hPS⟩
    · rintro ⟨hvC, hveven⟩
      obtain ⟨P, hPC, rfl⟩ := mem_hat.1 hvC
      exact toSymp_mem_hat ((hEvenSubP P).2 ⟨hPC, hveven⟩)
  have hCrank : C.rank = Fintype.card ι := by
    have hdisj : Disjoint S.hat (F2 ∙ x) := by
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv2
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact absurd hv1 hxNotMem
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq S.hat (F2 ∙ x)
    rw [← hChat, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (by
      rintro rfl; exact hxNotMem (zero_mem _))] at hfr
    have hSrank := S.rank_add_numLogical
    rw [rank] at hSrank ⊢
    omega
  have hCk0 : C.numLogical = 0 := by
    have := C.rank_add_numLogical; omega
  have hCselfDual : Symp.IsSelfDual C.hat :=
    Symp.isSelfDual_iff_finrank.2 ⟨C.isIsotropic_hat, hCrank⟩
  have hCminWt : ∀ v ∈ C.hat, v ≠ 0 → d ≤ Symp.weight v := by
    intro v hv hv0
    rw [hChat, Submodule.mem_sup] at hv
    obtain ⟨w, hw, y, hy, rfl⟩ := hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul, add_zero] at hv0 ⊢
      exact hpureHat w hw hv0
    · rw [one_smul]
      have hmemDual : w + x ∈ Symp.dual S.hat :=
        Submodule.add_mem _ (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat hw) hxDual
      have hnotS : w + x ∉ S.hat := fun h => by
        have hx' : x = w + (w + x) := by
          ext j; simp only [Pi.add_apply]
          generalize w j = u; generalize x j = v; revert u v; decide
        exact hxNotMem (hx' ▸ Submodule.add_mem _ hw h)
      by_contra hlt
      exact hnotS (distGE_iff_symp.1 hd (w + x) hmemDual (by omega))
  have hCpure : C.codeSpace.IsPure d := by
    rw [C.isPure_codeSpace_iff]
    intro j hj0 hjd
    have hA0 : C.weightCount j = 0 := by
      rw [weightCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv, hwt⟩
      have hv0 : v ≠ 0 := fun h => by rw [h, Symp.weight_zero] at hwt; omega
      have := hCminWt v hv hv0
      omega
    have hB0 : C.dualWeightCount j = 0 := by
      rw [dualWeightCount, Symp.isSelfDual_iff.1 hCselfDual]
      exact hA0
    exact ⟨hA0, hB0⟩
  exact ⟨C, hCk0, hCselfDual, hCpure, hCminWt, hEvenSubP, hEvenSubV⟩

/-- **Rains' "Moreover" — full structural even-subcode theorem for every `m ≥ 1` and every
stabilizer code** (E. M. Rains, *Quantum shadow enumerators*, quant-ph/9611001, v2, Theorem 15):

> Moreover, any `((6m − 1, K, 2m + 1))` is the even subcode of a `((6m − 1, 1, 2m + 1))`
> (in particular, `K = 2`).

For any qubit stabilizer code `S` on `6m − 1` qubits (`m ≥ 1`) with `k ≥ 1` logical qubits and
distance at least `2m + 1` (not assumed nondegenerate):

1. `S.numLogical = 1` (i.e. `K = 2`);
2. `S` is nondegenerate (`¬ S.IsDegenerateFor m` and `S.codeSpace.IsPure (2 * m + 1)`) and even
   (`∀ P ∈ S, Even P.weight`);
3. there exists a self-dual `[[6m − 1, 0, 2m + 1]]` stabilizer code `C : StabCode ι` — with
   `C.numLogical = 0` (`finrank ℂ C.codeSpace = 1`), `Symp.IsSelfDual C.hat`,
   `C.codeSpace.IsPure (2 * m + 1)`, and every nonzero `v ∈ C.hat` of weight at least `2m + 1` —
   whose even-weight subcode is `S` itself (`P ∈ S ↔ P ∈ C ∧ Even P.weight`, and
   `v ∈ S.hat ↔ v ∈ C.hat ∧ Even (Symp.weight v)`). -/
theorem exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one (S : StabCode ι) (m : ℕ)
    (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hk : 1 ≤ S.numLogical)
    (hd : S.DistGE (2 * m + 1)) :
    S.numLogical = 1 ∧
      ¬ S.IsDegenerateFor m ∧
      (∀ P ∈ S, Even P.weight) ∧
      ∃ C : StabCode ι,
        C.numLogical = 0 ∧
        Symp.IsSelfDual C.hat ∧
        C.codeSpace.IsPure (2 * m + 1) ∧
        (∀ v ∈ C.hat, v ≠ 0 → 2 * m + 1 ≤ Symp.weight v) ∧
        (∀ P : Pauli ι, P ∈ S ↔ P ∈ C ∧ Even P.weight) ∧
        (∀ v : Symp ι F2, v ∈ S.hat ↔ v ∈ C.hat ∧ Even (Symp.weight v)) := by
  have hK : 2 ≤ finrank ℂ S.codeSpace := by
    rw [S.finrank_codeSpace]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos hk)
  have hdQ : QCode.DistGE (X := fun _ : ι => F2) S.codeSpace (2 * m + 1) :=
    distGE_codeSpace_iff.2 hd
  obtain ⟨hK2, hpure, hevenQ, -⟩ :=
    S.codeSpace.isPure_and_even_of_card_eq_six_mul_sub_one m hm hn hK hdQ
  have hk1 : S.numLogical = 1 := by
    rw [S.finrank_codeSpace] at hK2
    have hpow : 2 ^ S.numLogical = 2 ^ 1 := by simpa using hK2
    exact Nat.pow_right_injective (by norm_num) hpow
  have hnd : ¬ S.IsDegenerateFor m :=
    (S.isPure_codeSpace_iff_not_isDegenerateFor hd).1 hpure
  have hevenHat : ∀ v ∈ S.hat, Even (Symp.weight v) := by
    intro v hv
    by_contra hnot
    have hodd : Odd (Symp.weight v) := Nat.not_even_iff_odd.1 hnot
    have h0 : S.weightCount (Symp.weight v) = 0 := by
      have hq := hevenQ (Symp.weight v) hodd
      rw [S.weightCoeff_codeSpace] at hq
      exact_mod_cast hq
    have hpos : 0 < S.weightCount (Symp.weight v) := by
      rw [weightCount]
      exact Set.ncard_pos (Set.toFinite _) |>.2 ⟨v, hv, rfl⟩
    omega
  have hevenS : ∀ P ∈ S, Even P.weight := fun P hP => hevenHat P.toSymp (toSymp_mem_hat hP)
  have hpureHat : ∀ v ∈ S.hat, v ≠ 0 → 2 * m + 1 ≤ Symp.weight v := by
    intro v hv hv0
    by_contra hlt
    have hwt0 : 0 < Symp.weight v := Nat.pos_of_ne_zero (fun h => hv0 (Symp.weight_eq_zero.1 h))
    have h0 : S.weightCount (Symp.weight v) = 0 :=
      (S.isPure_codeSpace_iff.1 hpure (Symp.weight v) hwt0 (by omega)).1
    have hpos : 0 < S.weightCount (Symp.weight v) := by
      rw [weightCount]
      exact Set.ncard_pos (Set.toFinite _) |>.2 ⟨v, hv, rfl⟩
    omega
  exact ⟨hk1, hnd, hevenS, S.exists_selfDual_evenSubcode_of_even_pure hk1 hd hevenHat hpureHat⟩

end StabCode
