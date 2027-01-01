/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.EvenSubcode

/-!
# Rains' Theorem 14: distance bound for self-dual (`K = 1`) quantum codes

E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001, v2; IEEE Trans. Inform. Theory 45
(1999), 2361–2366), Theorem 14, verbatim:

> If a `((6m + l, 1, d))` exists with `0 ≤ l ≤ 5`, then `d ≤ 2m + 2` for `l < 5`, and
> `d ≤ 2m + 3` for `l = 5`.

For a one-dimensional quantum code (`K = 1`), the distance in Rains' convention is the pure
distance (`QCode.IsPure d`, meaning `A_j = B_j = 0` for `0 < j < d`; equivalently for a
self-dual stabilizer code `S` with `S.numLogical = 0`, every nonzero `v ∈ S.hat` has weight at
least `d`).

This file proves, for **every** one-dimensional qubit quantum code `Q` (additive or nonadditive,
no integrality assumption) and every length `n = 6m + l ≥ 1` (`m ≥ 0`, `0 ≤ l ≤ 5`):

* `QCode.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one`: every `K = 1` code is self-dual
  (`B_j = A_j` for all `j`);
* `QCode.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one`: **Rains' shadow parity theorem** for
  general `K = 1` codes (`Sh_j = 0` whenever `j % 2 ≠ n % 2`);
* `QCode.shadowCoeff_eq_zero_of_isPure_six_mul_add_five`: for any pure `((6m + 5, 1, 2m + 3))`
  code, `Sh_j = 0` for all `j ≤ 2m + 1`;
* `QCode.rains_theorem_fourteen`: **Rains, quant-ph/9611001, Theorem 14**, for every `m ≥ 0`,
  `0 ≤ l ≤ 5`, and `1 ≤ 6m + l`: if `Q` is a pure `((6m + l, 1, d))` qubit code, then
  `l < 5 → d ≤ 2m + 2` and `l = 5 → d ≤ 2m + 3`;
* `QCode.even_and_shadow_eq_of_isPure_six_mul`: **extremal Type II theorem** — every pure
  `((6m, 1, 2m + 2))` qubit code (`m ≥ 1`, additive or nonadditive) is even (`A_i = 0` for all
  odd `i`) and satisfies `Sh_j = A_j` for every `j`;
* `QCode.enumerators_eq_of_isPure_six_mul`: **extremal enumerator uniqueness** — any two pure
  `((6m, 1, 2m + 2))` qubit codes (`m ≥ 1`) have identical `A_j`, `B_j`, and `Sh_j`;
* `QCode.enumerators_eq_of_isPure_six_mul_add_five`: **extremal enumerator uniqueness** — any
  two pure `((6m + 5, 1, 2m + 3))` qubit codes (`m ≥ 0`) have identical `A_j`, `B_j`, and `Sh_j`;
* `StabCode.rains_theorem_fourteen`, `StabCode.even_of_selfDual_six_mul`,
  `StabCode.evenSubcode_distGE_of_selfDual_six_mul_sub_one`, and
  `StabCode.distGE_iff_exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one`: the
  stabilizer-state specializations and the **exact `↔` characterization** of all
  `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer codes as the even-weight subcodes of self-dual
  `[[6m − 1, 0, 2m + 1]]` stabilizer codes for every `m ≥ 1`.

## Proof overview

Reusing the formal power series substitution `φ(X) = 8 X (1 − X) / (1 + X)²` (`RainsEvenSubcode.uW`)
and `PowerSeries.coeff_eq_coeff_subst`, the self-dual shadow identity
`∑_{k=0}^{⌊n/2⌋} Sh_{n−2k} (1 − 3X)^{2k} (1 + X)^{n−2k} = 2ⁿ A(1, X)` yields, for every pure
`((n, 1, d))` code and every `r < d`,

`(-1)^r ∑_{k=0}^{⌊n/2⌋} Sh_{n−2k} C(k, r) = 2ⁿ 8⁻ʳ [X^r] ((1−3X) (1+X)^{2r−1−n} (1−X)^{−r−1})`.

* For `n = 6m + l` with `0 ≤ l ≤ 4` (`n ≥ 1`), setting `r = 2m + 2` makes the left-hand side
  nonnegative while the right-hand side is strictly negative in closed binomial form against
  `(1 − X²)^{−(2m+3)}`.
* For `n = 6m + 5`, setting `r = 2m + 2` gives `C(3m + 3, 2m + 2) − 3 C(3m + 2, 2m + 2) = 0`,
  forcing `Sh_{6m+5−2k} = 0` for all `2m + 2 ≤ k ≤ 3m + 2`. Setting `r = 2m + 3` then gives `0`
  on the left-hand side against a strictly negative right-hand side.
-/

open Finset Module PowerSeries RainsEvenSubcode

namespace RainsTheoremFourteen

/-! ### Part 1: Power-series substitution for self-dual codes -/

/-- For any `N, k, r : ℕ` with `2 * k ≤ N`:
`(-1)^r C(k, r) = 8⁻ʳ [X^r] ((1−3X)^{2k+1} (1+X)^{N−2k} (1+X)^{2r−N−1} (1−X)^{−r−1})`. -/
theorem choose_eq_coeff_subst_selfDual (N k r : ℕ) (hk : 2 * k ≤ N) :
    (-1 : ℝ) ^ r * (k.choose r : ℝ) =
      ((8 : ℝ) ^ r)⁻¹ * coeff r (((1 - C 3 * X) ^ (2 * k) * d1p ^ (N - 2 * k)) *
        ((1 - C 3 * X) * w1p ^ (N + 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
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
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have hcancel2 : w1p ^ 2 * d1p ^ 2 = 1 := by rw [mul_comm]; exact hpow 2
  have hsplit : N + 1 = (2 * k + 1) + (N - 2 * k) := by omega
  have hcancelk : d1p ^ (N - 2 * k) * w1p ^ (N + 1) = w1p ^ (2 * k + 1) := by
    rw [hsplit, pow_add]
    calc d1p ^ (N - 2 * k) * (w1p ^ (2 * k + 1) * w1p ^ (N - 2 * k))
        = w1p ^ (2 * k + 1) * (d1p ^ (N - 2 * k) * w1p ^ (N - 2 * k)) := by ring
      _ = w1p ^ (2 * k + 1) := by rw [hpow, mul_one]
  have hser : ((1 - X : ℝ⟦X⟧) ^ k).subst (X * uW.val) * d⁄dX (X * uW.val) *
      (uW⁻¹.val : ℝ⟦X⟧) ^ (r + 1) =
      C ((8 : ℝ) ^ r)⁻¹ * (((1 - C 3 * X) ^ (2 * k) * d1p ^ (N - 2 * k)) *
        ((1 - C 3 * X) * w1p ^ (N + 1) * d1p ^ (2 * r) * w1m ^ (r + 1))) := by
    rw [hsub, derivative_X_mul_uW, huinv]
    calc (1 - C 3 * X) ^ (2 * k) * w1p ^ (2 * k) * (C 8 * (1 - C 3 * X) * w1p ^ 3) *
          (C ((8 : ℝ) ^ (r + 1))⁻¹ * w1m ^ (r + 1) * d1p ^ (2 * r + 2))
        = (C 8 * C ((8 : ℝ) ^ (r + 1))⁻¹) * (1 - C 3 * X) ^ (2 * k) * (1 - C 3 * X) *
            w1p ^ (2 * k + 1) * (w1p ^ 2 * d1p ^ 2) * d1p ^ (2 * r) * w1m ^ (r + 1) := by
          rw [pow_succ w1p (2 * k), pow_add d1p (2 * r) 2,
            show (3 : ℕ) = 1 + 2 from rfl, pow_add w1p 1 2, pow_one]
          ring
      _ = C ((8 : ℝ) ^ r)⁻¹ * ((1 - C 3 * X) ^ (2 * k) * (1 - C 3 * X) *
            (d1p ^ (N - 2 * k) * w1p ^ (N + 1)) * d1p ^ (2 * r) * w1m ^ (r + 1)) := by
          rw [hc8, hcancel2, mul_one, hcancelk]; ring
      _ = _ := by ring
  rw [← coeff_one_sub_X_pow k r, coeff_eq_coeff_subst uW ((1 - X : ℝ⟦X⟧) ^ k) r, hser, coeff_C_mul]

/-- Helper for extracting an even coefficient `coeff (2 * s)` of a degree-7 polynomial times
`E d`. -/
private theorem coeff_even_poly7_E (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) (d s : ℕ) :
    coeff (2 * s) ((C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 +
        C a₅ * X ^ 5 + C a₆ * X ^ 6 + C a₇ * X ^ 7) * E d) =
      a₀ * ((d + s).choose d : ℝ) +
      (if 1 ≤ s then a₂ * ((d + (s - 1)).choose d : ℝ) else 0) +
      (if 2 ≤ s then a₄ * ((d + (s - 2)).choose d : ℝ) else 0) +
      (if 3 ≤ s then a₆ * ((d + (s - 3)).choose d : ℝ) else 0) := by
  have h0 : (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 +
      C a₅ * X ^ 5 + C a₆ * X ^ 6 + C a₇ * X ^ 7) * E d =
      C a₀ * E d + C a₁ * (X ^ 1 * E d) + C a₂ * (X ^ 2 * E d) + C a₃ * (X ^ 3 * E d) +
      C a₄ * (X ^ 4 * E d) + C a₅ * (X ^ 5 * E d) + C a₆ * (X ^ 6 * E d) +
      C a₇ * (X ^ 7 * E d) := by ring
  rw [h0]
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_E_even]
  have hodd : ∀ c : ℕ, c % 2 = 1 → (if c ≤ 2 * s then coeff (2 * s - c) (E d) else 0) = 0 := by
    intro c hc
    split_ifs with h
    · rw [show 2 * s - c = 2 * ((2 * s - c) / 2) + 1 by omega, coeff_E_odd]
    · rfl
  have heven : ∀ c : ℕ, c % 2 = 0 →
      (if c ≤ 2 * s then coeff (2 * s - c) (E d) else 0) =
        if c / 2 ≤ s then ((d + (s - c / 2)).choose d : ℝ) else 0 := by
    intro c hc
    split_ifs with h1 h2 h2
    · rw [show 2 * s - c = 2 * (s - c / 2) by omega, coeff_E_even]
    · omega
    · omega
    · rfl
  rw [hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide), hodd 7 (by decide),
    heven 2 (by decide), heven 4 (by decide), heven 6 (by decide)]
  norm_num

/-- Helper for extracting an odd coefficient `coeff (2 * s + 1)` of a degree-5 polynomial times
`E d`. -/
private theorem coeff_odd_poly5_E (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (d s : ℕ) :
    coeff (2 * s + 1) ((C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 +
        C a₅ * X ^ 5) * E d) =
      a₁ * ((d + s).choose d : ℝ) +
      (if 1 ≤ s then a₃ * ((d + (s - 1)).choose d : ℝ) else 0) +
      (if 2 ≤ s then a₅ * ((d + (s - 2)).choose d : ℝ) else 0) := by
  have h0 : (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 + C a₅ * X ^ 5) * E d =
      C a₀ * E d + C a₁ * (X ^ 1 * E d) + C a₂ * (X ^ 2 * E d) + C a₃ * (X ^ 3 * E d) +
      C a₄ * (X ^ 4 * E d) + C a₅ * (X ^ 5 * E d) := by ring
  rw [h0]
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_E_odd]
  have hev : ∀ c : ℕ, c % 2 = 0 →
      (if c ≤ 2 * s + 1 then coeff (2 * s + 1 - c) (E d) else 0) = 0 := by
    intro c hc
    split_ifs with h
    · rw [show 2 * s + 1 - c = 2 * ((2 * s + 1 - c) / 2) + 1 by omega, coeff_E_odd]
    · rfl
  have hodd : ∀ c : ℕ, c % 2 = 1 →
      (if c ≤ 2 * s + 1 then coeff (2 * s + 1 - c) (E d) else 0) =
        if c / 2 ≤ s then ((d + (s - c / 2)).choose d : ℝ) else 0 := by
    intro c hc
    split_ifs with h1 h2 h2
    · rw [show 2 * s + 1 - c = 2 * (s - c / 2) by omega, coeff_E_even]
    · omega
    · omega
    · rfl
  rw [hev 2 (by decide), hev 4 (by decide),
    hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide)]
  norm_num

/-- Binomial identity `C(3m + 3, 2m + 2) = 3 C(3m + 2, 2m + 2)` for every `m ≥ 0`. -/
private theorem choose_three_add_three (m : ℕ) :
    ((3 * m + 3).choose (2 * m + 2) : ℝ) = 3 * ((3 * m + 2).choose (2 * m + 2) : ℝ) := by
  have hN : (3 * m + 3).choose (2 * m + 2) * (m + 1) =
      (3 * m + 2).choose (2 * m + 2) * (3 * m + 3) := by
    have hb := Nat.choose_symm (show 2 * m + 2 ≤ 3 * m + 3 by omega)
    have hc := Nat.choose_symm (show 2 * m + 2 ≤ 3 * m + 2 by omega)
    rw [show 3 * m + 3 - (2 * m + 2) = m + 1 by omega] at hb
    rw [show 3 * m + 2 - (2 * m + 2) = m by omega] at hc
    have hd := Nat.add_one_mul_choose_eq (3 * m + 2) m
    rw [← hb, ← hc]; linarith
  have hR : ((3 * m + 3).choose (2 * m + 2) : ℝ) * ((m : ℝ) + 1) =
      ((3 * m + 2).choose (2 * m + 2) : ℝ) * (3 * (m : ℝ) + 3) := by
    exact_mod_cast hN
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hm1
  linarith

/-- Binomial inequality `C(3m + 4, 2m + 3) ≤ 4 C(3m + 3, 2m + 3)` for every `m ≥ 0`. -/
private theorem choose_three_add_four_le (m : ℕ) :
    ((3 * m + 4).choose (2 * m + 3) : ℝ) ≤ 4 * ((3 * m + 3).choose (2 * m + 3) : ℝ) := by
  have hN : (3 * m + 4).choose (2 * m + 3) * (m + 1) =
      (3 * m + 3).choose (2 * m + 3) * (3 * m + 4) := by
    have hb := Nat.choose_symm (show 2 * m + 3 ≤ 3 * m + 4 by omega)
    have hc := Nat.choose_symm (show 2 * m + 3 ≤ 3 * m + 3 by omega)
    rw [show 3 * m + 4 - (2 * m + 3) = m + 1 by omega] at hb
    rw [show 3 * m + 3 - (2 * m + 3) = m by omega] at hc
    have hd := Nat.add_one_mul_choose_eq (3 * m + 3) m
    rw [← hb, ← hc]; linarith
  have hR : ((3 * m + 4).choose (2 * m + 3) : ℝ) * ((m : ℝ) + 1) =
      ((3 * m + 3).choose (2 * m + 3) : ℝ) * (3 * (m : ℝ) + 4) := by
    exact_mod_cast hN
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc0 : (0 : ℝ) ≤ ((3 * m + 3).choose (2 * m + 3) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Kernel identity for `N = 6m + l` (`l ≤ 4`) at `r = 2m + 2`:
`(1 − 3X) w1p^{6m+l+1} d1p^{4m+4} w1m^{2m+3} = (1 − 3X) d1p^{6−l} E (2m + 2)`. -/
private theorem kernel_lt_five (m l : ℕ) (hl : l ≤ 4) :
    (1 - C 3 * X) * w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2)) * w1m ^ (2 * m + 2 + 1) =
      ((1 - C 3 * X) * d1p ^ (6 - l)) * E (2 * m + 2) := by
  rw [E_eq_w1p_mul_w1m]
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have h1 : w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2)) =
      d1p ^ (6 - l) * w1p ^ (2 * m + 3) := by
    by_cases hle : 2 * (2 * m + 2) ≤ 6 * m + l + 1
    · have ha : w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2)) =
          w1p ^ (2 * m + l - 3) := by
        rw [show 6 * m + l + 1 = (2 * m + l - 3) + 2 * (2 * m + 2) by omega, pow_add]
        calc w1p ^ (2 * m + l - 3) * w1p ^ (2 * (2 * m + 2)) * d1p ^ (2 * (2 * m + 2))
            = w1p ^ (2 * m + l - 3) * (d1p ^ (2 * (2 * m + 2)) * w1p ^ (2 * (2 * m + 2))) := by
              ring
          _ = w1p ^ (2 * m + l - 3) := by rw [hpow, mul_one]
      have hb : d1p ^ (6 - l) * w1p ^ (2 * m + 3) = w1p ^ (2 * m + l - 3) := by
        rw [show 2 * m + 3 = (2 * m + l - 3) + (6 - l) by omega, pow_add]
        calc d1p ^ (6 - l) * (w1p ^ (2 * m + l - 3) * w1p ^ (6 - l))
            = w1p ^ (2 * m + l - 3) * (d1p ^ (6 - l) * w1p ^ (6 - l)) := by ring
          _ = w1p ^ (2 * m + l - 3) := by rw [hpow, mul_one]
      rw [ha, hb]
    · have ha : w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2)) =
          d1p ^ (3 - (2 * m + l)) := by
        rw [show 2 * (2 * m + 2) = (6 * m + l + 1) + (3 - (2 * m + l)) by omega, pow_add d1p]
        calc w1p ^ (6 * m + l + 1) * (d1p ^ (6 * m + l + 1) * d1p ^ (3 - (2 * m + l)))
            = (d1p ^ (6 * m + l + 1) * w1p ^ (6 * m + l + 1)) * d1p ^ (3 - (2 * m + l)) := by ring
          _ = d1p ^ (3 - (2 * m + l)) := by rw [hpow, one_mul]
      have hb : d1p ^ (6 - l) * w1p ^ (2 * m + 3) = d1p ^ (3 - (2 * m + l)) := by
        rw [show 6 - l = (2 * m + 3) + (3 - (2 * m + l)) by omega, pow_add d1p]
        calc d1p ^ (2 * m + 3) * d1p ^ (3 - (2 * m + l)) * w1p ^ (2 * m + 3)
            = (d1p ^ (2 * m + 3) * w1p ^ (2 * m + 3)) * d1p ^ (3 - (2 * m + l)) := by ring
          _ = d1p ^ (3 - (2 * m + l)) := by rw [hpow, one_mul]
      rw [ha, hb]
  calc (1 - C 3 * X) * w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2)) * w1m ^ (2 * m + 2 + 1)
      = (1 - C 3 * X) * (w1p ^ (6 * m + l + 1) * d1p ^ (2 * (2 * m + 2))) * w1m ^ (2 * m + 3) := by
        ring
    _ = (1 - C 3 * X) * (d1p ^ (6 - l) * w1p ^ (2 * m + 3)) * w1m ^ (2 * m + 3) := by rw [h1]
    _ = _ := by ring

/-- Strict negativity of `coeff (2m + 2)` of `(1 − 3X) (1 + X)^{6 − l} E (2m + 2)` for all
`0 ≤ l ≤ 4` with `1 ≤ 6m + l`. -/
theorem coeff_kernel_lt_five_neg (m l : ℕ) (hl : l ≤ 4) (hN : 1 ≤ 6 * m + l) :
    coeff (2 * m + 2) (((1 - C 3 * X) * d1p ^ (6 - l)) * E (2 * m + 2)) < 0 := by
  have hC := choose_three_add_three m
  have hc2_pos : (0 : ℝ) < ((3 * m + 2).choose (2 * m + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 * m + 2 ≤ 3 * m + 2 by omega)
  have hc1_nonneg : (0 : ℝ) ≤ ((3 * m + 1).choose (2 * m + 2) : ℝ) := Nat.cast_nonneg _
  have hc0_nonneg : (0 : ℝ) ≤ ((3 * m).choose (2 * m + 2) : ℝ) := Nat.cast_nonneg _
  have hcoeff : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ,
      coeff (2 * m + 2) ((C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 +
          C a₅ * X ^ 5 + C a₆ * X ^ 6 + C a₇ * X ^ 7) * E (2 * m + 2)) =
        a₀ * ((3 * m + 3).choose (2 * m + 2) : ℝ) +
        a₂ * ((3 * m + 2).choose (2 * m + 2) : ℝ) +
        (if 1 ≤ m then a₄ * ((3 * m + 1).choose (2 * m + 2) : ℝ) else 0) +
        (if 2 ≤ m then a₆ * ((3 * m).choose (2 * m + 2) : ℝ) else 0) := by
    intro a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
    have := coeff_even_poly7_E a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ (2 * m + 2) (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, ite_eq_left (by omega),
      show 2 * m + 2 + (m + 1) = 3 * m + 3 by omega,
      show 2 * m + 2 + (m + 1 - 1) = 3 * m + 2 by omega] at this
    rw [this]
    congr 1
    · congr 1
      split_ifs with h1 h2 h2
      · rw [show 2 * m + 2 + (m + 1 - 2) = 3 * m + 1 by omega]
      · omega
      · omega
      · rfl
    · split_ifs with h1 h2 h2
      · rw [show 2 * m + 2 + (m + 1 - 3) = 3 * m by omega]
      · omega
      · omega
      · rfl
  interval_cases l
  · -- l = 0, so m ≥ 1, 6 - l = 6
    have hm1 : 1 ≤ m := by omega
    have hpoly : (1 - C 3 * X) * d1p ^ 6 =
        C 1 + C 3 * X + C (-3) * X ^ 2 + C (-25) * X ^ 3 + C (-45) * X ^ 4 +
          C (-39) * X ^ 5 + C (-17) * X ^ 6 + C (-3) * X ^ 7 := by
      simp only [d1p, map_neg, map_ofNat, map_one]; ring
    rw [hpoly, hcoeff, ite_eq_left hm1]
    have hc1_pos : (0 : ℝ) < ((3 * m + 1).choose (2 * m + 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 * m + 2 ≤ 3 * m + 1 by omega)
    split_ifs <;> linarith
  · -- l = 1, 6 - l = 5
    have hpoly : (1 - C 3 * X) * d1p ^ 5 =
        C 1 + C 2 * X + C (-5) * X ^ 2 + C (-20) * X ^ 3 + C (-25) * X ^ 4 +
          C (-14) * X ^ 5 + C (-3) * X ^ 6 + C 0 * X ^ 7 := by
      simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [hpoly, hcoeff]
    split_ifs <;> linarith
  · -- l = 2, 6 - l = 4
    have hpoly : (1 - C 3 * X) * d1p ^ 4 =
        C 1 + C 1 * X + C (-6) * X ^ 2 + C (-14) * X ^ 3 + C (-11) * X ^ 4 +
          C (-3) * X ^ 5 + C 0 * X ^ 6 + C 0 * X ^ 7 := by
      simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [hpoly, hcoeff]
    split_ifs <;> linarith
  · -- l = 3, 6 - l = 3
    have hpoly : (1 - C 3 * X) * d1p ^ 3 =
        C 1 + C 0 * X + C (-6) * X ^ 2 + C (-8) * X ^ 3 + C (-3) * X ^ 4 +
          C 0 * X ^ 5 + C 0 * X ^ 6 + C 0 * X ^ 7 := by
      simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [hpoly, hcoeff]
    split_ifs <;> linarith
  · -- l = 4, 6 - l = 2
    have hpoly : (1 - C 3 * X) * d1p ^ 2 =
        C 1 + C (-1) * X + C (-5) * X ^ 2 + C (-3) * X ^ 3 + C 0 * X ^ 4 +
          C 0 * X ^ 5 + C 0 * X ^ 6 + C 0 * X ^ 7 := by
      simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
    rw [hpoly, hcoeff]
    split_ifs <;> linarith

/-- Kernel simplification and vanishing at `N = 6m + 5`, `r = 2m + 2`. -/
theorem coeff_kernel_five_even_eq_zero (m : ℕ) :
    coeff (2 * m + 2)
      ((1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2)) * w1m ^ (2 * m + 2 + 1)) =
      0 := by
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have h1 : w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2)) = d1p * w1p ^ (2 * m + 3) := by
    have ha : w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2)) = w1p ^ (2 * m + 2) := by
      rw [show 6 * m + 5 + 1 = (2 * m + 2) + 2 * (2 * m + 2) by omega, pow_add]
      calc w1p ^ (2 * m + 2) * w1p ^ (2 * (2 * m + 2)) * d1p ^ (2 * (2 * m + 2))
          = w1p ^ (2 * m + 2) * (d1p ^ (2 * (2 * m + 2)) * w1p ^ (2 * (2 * m + 2))) := by ring
        _ = w1p ^ (2 * m + 2) := by rw [hpow, mul_one]
    have hb : d1p * w1p ^ (2 * m + 3) = w1p ^ (2 * m + 2) := by
      rw [pow_succ, ← mul_assoc, mul_comm d1p (w1p ^ (2 * m + 2)), mul_assoc, d1p_mul, mul_one]
    rw [ha, hb]
  have hpoly : (1 - C 3 * X) * d1p =
      C 1 + C (-2) * X + C (-3) * X ^ 2 + C 0 * X ^ 3 + C 0 * X ^ 4 +
        C 0 * X ^ 5 + C 0 * X ^ 6 + C 0 * X ^ 7 := by
    simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
  have hker : (1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2)) *
      w1m ^ (2 * m + 2 + 1) =
      (C 1 + C (-2) * X + C (-3) * X ^ 2 + C 0 * X ^ 3 + C 0 * X ^ 4 +
        C 0 * X ^ 5 + C 0 * X ^ 6 + C 0 * X ^ 7) * E (2 * m + 2) := by
    rw [E_eq_w1p_mul_w1m, ← hpoly]
    calc (1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2)) * w1m ^ (2 * m + 2 + 1)
        = (1 - C 3 * X) * (w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 2))) *
            w1m ^ (2 * m + 3) := by ring
      _ = ((1 - C 3 * X) * d1p) * (w1p ^ (2 * m + 3) * w1m ^ (2 * m + 3)) := by rw [h1]; ring
  have hce := coeff_even_poly7_E 1 (-2) (-3) 0 0 0 0 0 (2 * m + 2) (m + 1)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, ite_eq_left (by omega),
    show 2 * m + 2 + (m + 1) = 3 * m + 3 by omega,
    show 2 * m + 2 + (m + 1 - 1) = 3 * m + 2 by omega] at hce
  rw [hker, hce]
  have hC := choose_three_add_three m
  split_ifs <;> linarith

/-- Kernel simplification and strict negativity at `N = 6m + 5`, `r = 2m + 3`. -/
theorem coeff_kernel_five_odd_neg (m : ℕ) :
    coeff (2 * m + 3)
      ((1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) * w1m ^ (2 * m + 3 + 1)) <
      0 := by
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have h1 : w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) = d1p ^ 4 * w1p ^ (2 * m + 4) := by
    have ha : w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) = w1p ^ (2 * m) := by
      rw [show 6 * m + 5 + 1 = (2 * m) + 2 * (2 * m + 3) by omega, pow_add]
      calc w1p ^ (2 * m) * w1p ^ (2 * (2 * m + 3)) * d1p ^ (2 * (2 * m + 3))
          = w1p ^ (2 * m) * (d1p ^ (2 * (2 * m + 3)) * w1p ^ (2 * (2 * m + 3))) := by ring
        _ = w1p ^ (2 * m) := by rw [hpow, mul_one]
    have hb : d1p ^ 4 * w1p ^ (2 * m + 4) = w1p ^ (2 * m) := by
      rw [pow_add w1p (2 * m) 4]
      calc d1p ^ 4 * (w1p ^ (2 * m) * w1p ^ 4)
          = w1p ^ (2 * m) * (d1p ^ 4 * w1p ^ 4) := by ring
        _ = w1p ^ (2 * m) := by rw [hpow, mul_one]
    rw [ha, hb]
  have hpoly : (1 - C 3 * X) * d1p ^ 4 =
      C 1 + C 1 * X + C (-6) * X ^ 2 + C (-14) * X ^ 3 + C (-11) * X ^ 4 + C (-3) * X ^ 5 := by
    simp only [d1p, map_neg, map_ofNat, map_one]; ring
  have hker : (1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) *
      w1m ^ (2 * m + 3 + 1) =
      (C 1 + C 1 * X + C (-6) * X ^ 2 + C (-14) * X ^ 3 + C (-11) * X ^ 4 +
        C (-3) * X ^ 5) * E (2 * m + 3) := by
    rw [E_eq_w1p_mul_w1m, ← hpoly]
    calc (1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) * w1m ^ (2 * m + 3 + 1)
        = (1 - C 3 * X) * (w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3))) *
            w1m ^ (2 * m + 4) := by ring
      _ = ((1 - C 3 * X) * d1p ^ 4) * (w1p ^ (2 * m + 4) * w1m ^ (2 * m + 4)) := by rw [h1]; ring
  have hco := coeff_odd_poly5_E 1 1 (-6) (-14) (-11) (-3) (2 * m + 3) (m + 1)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, ite_eq_left (by omega),
    show 2 * m + 3 + (m + 1) = 3 * m + 4 by omega,
    show 2 * m + 3 + (m + 1 - 1) = 3 * m + 3 by omega] at hco
  rw [hker, hco]
  have hle := choose_three_add_four_le m
  have hc3_pos : (0 : ℝ) < ((3 * m + 3).choose (2 * m + 3) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 * m + 3 ≤ 3 * m + 3 by omega)
  have hc2_nonneg : (0 : ℝ) ≤ ((3 * m + 2).choose (2 * m + 3) : ℝ) := Nat.cast_nonneg _
  split_ifs with h2
  · rw [show 2 * m + 3 + (m + 1 - 2) = 3 * m + 2 by omega]; linarith
  · linarith

/-- At `N = 6m`, `r = 2m`:
`[X^{2m}] ((1 − 3X) w1p^{6m+1} d1p^{4m} w1m^{2m+1}) = C(3m, 2m)`. -/
theorem coeff_kernel_six_mul_even (m : ℕ) :
    coeff (2 * m)
      ((1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m)) * w1m ^ (2 * m + 1)) =
      ((3 * m).choose (2 * m) : ℝ) := by
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have h1 : w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m)) = w1p ^ (2 * m + 1) := by
    rw [show 6 * m + 1 = (2 * m + 1) + 2 * (2 * m) by omega, pow_add]
    calc w1p ^ (2 * m + 1) * w1p ^ (2 * (2 * m)) * d1p ^ (2 * (2 * m))
        = w1p ^ (2 * m + 1) * (d1p ^ (2 * (2 * m)) * w1p ^ (2 * (2 * m))) := by ring
      _ = w1p ^ (2 * m + 1) := by rw [hpow, mul_one]
  have hker : (1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m)) * w1m ^ (2 * m + 1) =
      (C 1 + C (-3) * X + C 0 * X ^ 2 + C 0 * X ^ 3 + C 0 * X ^ 4 + C 0 * X ^ 5 +
        C 0 * X ^ 6 + C 0 * X ^ 7) * E (2 * m) := by
    rw [E_eq_w1p_mul_w1m]
    calc (1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m)) * w1m ^ (2 * m + 1)
        = (1 - C 3 * X) * (w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m))) * w1m ^ (2 * m + 1) := by ring
      _ = (1 - C 3 * X) * (w1p ^ (2 * m + 1) * w1m ^ (2 * m + 1)) := by rw [h1]; ring
      _ = _ := by
        congr 1; simp only [map_neg, map_ofNat, map_one, map_zero]; ring
  rw [hker, coeff_even_poly7_E]
  rw [show 2 * m + m = 3 * m by omega]
  split_ifs <;> ring

/-- At `N = 6m`, `r = 2m + 1` (`m ≥ 1`):
`[X^{2m+1}] ((1 − 3X) w1p^{6m+1} d1p^{4m+2} w1m^{2m+2}) = −8 C(3m, 2m + 1)`. -/
theorem coeff_kernel_six_mul_odd (m : ℕ) (hm : 1 ≤ m) :
    coeff (2 * m + 1)
      ((1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1)) * w1m ^ (2 * m + 1 + 1)) =
      -8 * ((3 * m).choose (2 * m + 1) : ℝ) := by
  have hpow : ∀ n : ℕ, d1p ^ n * w1p ^ n = 1 := fun n => by rw [← mul_pow, d1p_mul, one_pow]
  have h1 : w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1)) = d1p ^ 3 * w1p ^ (2 * m + 2) := by
    have ha : w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1)) = w1p ^ (2 * m - 1) := by
      rw [show 6 * m + 1 = (2 * m - 1) + 2 * (2 * m + 1) by omega, pow_add]
      calc w1p ^ (2 * m - 1) * w1p ^ (2 * (2 * m + 1)) * d1p ^ (2 * (2 * m + 1))
          = w1p ^ (2 * m - 1) * (d1p ^ (2 * (2 * m + 1)) * w1p ^ (2 * (2 * m + 1))) := by ring
        _ = w1p ^ (2 * m - 1) := by rw [hpow, mul_one]
    have hb : d1p ^ 3 * w1p ^ (2 * m + 2) = w1p ^ (2 * m - 1) := by
      rw [show 2 * m + 2 = (2 * m - 1) + 3 by omega, pow_add w1p]
      calc d1p ^ 3 * (w1p ^ (2 * m - 1) * w1p ^ 3)
          = w1p ^ (2 * m - 1) * (d1p ^ 3 * w1p ^ 3) := by ring
        _ = w1p ^ (2 * m - 1) := by rw [hpow, mul_one]
    rw [ha, hb]
  have hpoly : (1 - C 3 * X) * d1p ^ 3 =
      C 1 + C 0 * X + C (-6) * X ^ 2 + C (-8) * X ^ 3 + C (-3) * X ^ 4 + C 0 * X ^ 5 := by
    simp only [d1p, map_neg, map_ofNat, map_one, map_zero]; ring
  have hker : (1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1)) *
      w1m ^ (2 * m + 1 + 1) =
      (C 1 + C 0 * X + C (-6) * X ^ 2 + C (-8) * X ^ 3 + C (-3) * X ^ 4 + C 0 * X ^ 5) *
        E (2 * m + 1) := by
    rw [E_eq_w1p_mul_w1m, ← hpoly]
    calc (1 - C 3 * X) * w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1)) * w1m ^ (2 * m + 1 + 1)
        = (1 - C 3 * X) * (w1p ^ (6 * m + 1) * d1p ^ (2 * (2 * m + 1))) *
            w1m ^ (2 * m + 2) := by ring
      _ = ((1 - C 3 * X) * d1p ^ 3) * (w1p ^ (2 * m + 2) * w1m ^ (2 * m + 2)) := by rw [h1]; ring
  rw [hker, coeff_odd_poly5_E, ite_eq_left hm, show 2 * m + 1 + (m - 1) = 3 * m by omega]
  split_ifs <;> ring

end RainsTheoremFourteen

/-! ### Part 2: Self-duality, shadow parity, and Rains' Theorem 14 for `QCode` -/

namespace QCode

open RainsTheoremFourteen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- Every one-dimensional quantum code (`K = 1`) is self-dual: `B_j = A_j` for every `j`. -/
theorem dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one (hK : finrank ℂ Q = 1) (j : ℕ) :
    Q.dualWeightCoeff j = Q.weightCoeff j := by
  have hdist : DistGE (X := fun _ : ι => F2) Q (j + 1) := by
    rw [← le_distance_iff, Q.distance_eq_top_of_finrank_le_one (by omega)]
    exact le_top
  exact (hdist.weightCoeff_eq (Nat.lt_succ_self j)).symm

/-- Every one-dimensional quantum code has `B(x, y) = A(x, y)`. -/
theorem dualWeightEnumerator_eq_weightEnumerator_of_finrank_eq_one (hK : finrank ℂ Q = 1)
    (x y : ℝ) : Q.dualWeightEnumerator x y = Q.weightEnumerator x y := by
  simp only [dualWeightEnumerator, weightEnumerator,
    Q.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK]

/-- Shadow reflection identity for any `K = 1` quantum code: `Sh(x, −y) = (−1)ⁿ Sh(x, y)`. -/
theorem shadowEnumerator_neg_right_of_finrank_eq_one (hK : finrank ℂ Q = 1) (x y : ℝ) :
    Q.shadowEnumerator x (-y) = (-1 : ℝ) ^ Fintype.card ι * Q.shadowEnumerator x y := by
  have h2n_ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 := Q.shadow_macWilliams_enumerator x (-y)
  have h2 := Q.shadow_macWilliams_enumerator x y
  have hM := Q.macWilliams_enumerator (3 * y - x) (x + y)
  rw [hK, Nat.cast_one, one_mul] at h1 h2 hM
  rw [Q.dualWeightEnumerator_eq_weightEnumerator_of_finrank_eq_one hK] at hM
  have harg1 : x + 3 * -y = (-1) * (3 * y - x) := by ring
  have harg2 : -y - x = (-1) * (x + y) := by ring
  have harg3 : (3 * y - x) + 3 * (x + y) = 2 * (x + 3 * y) := by ring
  have harg4 : (3 * y - x) - (x + y) = 2 * (y - x) := by ring
  rw [harg1, harg2, Q.weightEnumerator_smul (-1)] at h1
  rw [harg3, harg4, Q.weightEnumerator_smul 2] at hM
  have hA : Q.weightEnumerator (3 * y - x) (x + y) = Q.weightEnumerator (x + 3 * y) (y - x) :=
    mul_left_cancel₀ h2n_ne hM
  rw [hA, ← h2] at h1
  exact mul_left_cancel₀ h2n_ne (by linear_combination h1)

/-- **Rains' shadow parity theorem** for every one-dimensional quantum code (`K = 1`, additive or
nonadditive): `Sh_j = 0` whenever `j % 2 ≠ n % 2`. -/
theorem shadowCoeff_eq_zero_of_parity_of_finrank_eq_one (hK : finrank ℂ Q = 1) {j : ℕ}
    (hpar : j % 2 ≠ Fintype.card ι % 2) : Q.shadowCoeff j = 0 := by
  by_cases hj : j ≤ Fintype.card ι
  · let P : Polynomial ℝ :=
      ∑ i ∈ range (Fintype.card ι + 1), Polynomial.C (Q.shadowCoeff i) * Polynomial.X ^ i
    let Qp : Polynomial ℝ :=
      ∑ i ∈ range (Fintype.card ι + 1),
        Polynomial.C ((-1 : ℝ) ^ i * Q.shadowCoeff i) * Polynomial.X ^ i
    have heq : Qp = Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * P := by
      apply Polynomial.funext
      intro y
      have hL : Qp.eval y = Q.shadowEnumerator 1 (-y) := by
        rw [QCode.shadowEnumerator_one_left]
        change (Polynomial.evalRingHom y) Qp = _
        simp only [Qp, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        refine sum_congr rfl fun i _ => ?_
        rw [show (-y : ℝ) = (-1) * y by ring, mul_pow]; ring
      have hR : (Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * P).eval y =
          (-1 : ℝ) ^ Fintype.card ι * Q.shadowEnumerator 1 y := by
        rw [QCode.shadowEnumerator_one_left]
        change (Polynomial.evalRingHom y) (Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) * P) = _
        simp only [P, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hL, hR]
      exact Q.shadowEnumerator_neg_right_of_finrank_eq_one hK 1 y
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) heq
    have hcoeff_sum : ∀ f : ℕ → ℝ,
        (∑ i ∈ range (Fintype.card ι + 1), Polynomial.C (f i) * Polynomial.X ^ i).coeff j =
          f j := fun f => by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_of_le hj, ↓reduceIte]
    simp only [Qp, P, Polynomial.coeff_C_mul] at hc
    rw [hcoeff_sum, hcoeff_sum] at hc
    rcases Nat.even_or_odd j with hjE | hjO
    · have hj0 : j % 2 = 0 := Nat.even_iff.1 hjE
      have hnO : Odd (Fintype.card ι) := Nat.odd_iff.2 (by omega)
      rw [Even.neg_one_pow hjE, Odd.neg_one_pow hnO] at hc; linarith
    · have hj1 : j % 2 = 1 := Nat.odd_iff.1 hjO
      have hnE : Even (Fintype.card ι) := Nat.even_iff.2 (by omega)
      rw [Odd.neg_one_pow hjO, Even.neg_one_pow hnE] at hc; linarith
  · exact Q.shadowCoeff_eq_zero_of_card_lt (by omega)

/-- Power-series identity for any `K = 1` quantum code on `n` qubits:
`∑_{k=0}^{⌊n/2⌋} Sh_{n−2k} (1 − 3X)^{2k} (1 + X)^{n−2k} = 2ⁿ ∑_{j=0}^n A_j X^j`. -/
theorem shadow_selfDual_powerSeries_eq (hK : finrank ℂ Q = 1) :
    ∑ k ∈ range (Fintype.card ι / 2 + 1),
        C (Q.shadowCoeff (Fintype.card ι - 2 * k)) * (1 - C 3 * X) ^ (2 * k) *
          d1p ^ (Fintype.card ι - 2 * k) =
      C ((2 : ℝ) ^ Fintype.card ι) *
        ∑ j ∈ range (Fintype.card ι + 1), C (Q.weightCoeff j) * X ^ j := by
  set N := Fintype.card ι
  let PL : Polynomial ℝ :=
    ∑ k ∈ range (N / 2 + 1),
      Polynomial.C (Q.shadowCoeff (N - 2 * k)) *
        (1 - Polynomial.C 3 * Polynomial.X) ^ (2 * k) *
        (1 + Polynomial.X) ^ (N - 2 * k)
  let PR : Polynomial ℝ :=
    Polynomial.C ((2 : ℝ) ^ N) *
      ∑ j ∈ range (N + 1), Polynomial.C (Q.weightCoeff j) * Polynomial.X ^ j
  have hpoly : PL = PR := by
    apply Polynomial.funext
    intro y
    have hSh : Q.shadowEnumerator (1 - 3 * y) (1 + y) = (2 : ℝ) ^ N * Q.weightEnumerator 1 y := by
      have h := Q.shadow_macWilliams_enumerator (1 - 3 * y) (1 + y)
      rw [hK, Nat.cast_one, one_mul,
        show (1 - 3 * y) + 3 * (1 + y) = 4 * 1 by ring,
        show (1 + y) - (1 - 3 * y) = 4 * y by ring,
        Q.weightEnumerator_smul 4 1 y] at h
      have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
      rw [h4] at h
      exact mul_left_cancel₀ (pow_ne_zero N two_ne_zero) (by linear_combination h)
    have hL : PL.eval y = Q.shadowEnumerator (1 - 3 * y) (1 + y) := by
      change (Polynomial.evalRingHom y) PL = _
      simp only [PL, map_sum, map_mul, map_pow, map_sub, map_add, map_one,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      rw [QCode.shadowEnumerator]
      -- Reindex `k ∈ range (N/2 + 1)` to `{j ∈ range (N + 1) | j % 2 = N % 2}` via `k ↦ N - 2*k`
      symm
      rw [← sum_filter_add_sum_filter_not (range (N + 1)) (fun j => j % 2 = N % 2)]
      have hzero : ∑ j ∈ (range (N + 1)).filter (fun j => ¬ j % 2 = N % 2),
          Q.shadowCoeff j * (1 - 3 * y) ^ (N - j) * (1 + y) ^ j = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [Q.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK (mem_filter.1 hj).2,
          zero_mul, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_nbij' (fun j => (N - j) / 2) (fun k => N - 2 * k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h1 := mem_range.1 (mem_filter.1 hj).1
        exact mem_range.2 (by omega)
      · intro k hk
        have h1 := mem_range.1 hk
        exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
      · intro j hj
        have h1 := mem_range.1 (mem_filter.1 hj).1
        have h2 := (mem_filter.1 hj).2
        omega
      · intro k hk
        have h1 := mem_range.1 hk
        omega
      · intro j hj
        have h1 := mem_range.1 (mem_filter.1 hj).1
        have h2 := (mem_filter.1 hj).2
        rw [show 2 * ((N - j) / 2) = N - j by omega, show N - (N - j) = j by omega]
    have hR : PR.eval y = (2 : ℝ) ^ N * Q.weightEnumerator 1 y := by
      rw [QCode.weightEnumerator_one_left]
      change (Polynomial.evalRingHom y) PR = _
      simp only [PR, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      rfl
    rw [hL, hR, hSh]
  have hps := congrArg Polynomial.coeToPowerSeries.ringHom hpoly
  simp only [PL, PR, map_sum, map_mul, map_pow, map_sub, map_add, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hps
  simpa only [d1p, map_pow, map_ofNat] using hps

/-- **Master moment identity for pure self-dual `((n, 1, d))` quantum codes**:
for every `r < d`,
`(-1)^r ∑_{k=0}^{⌊n/2⌋} Sh_{n−2k} C(k, r) = 2ⁿ 8⁻ʳ [X^r] ((1−3X) (1+X)^{2r−1−n} (1−X)^{−r−1})`. -/
theorem sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one {d r : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsPure d) (hr : r < d) :
    (-1 : ℝ) ^ r * ∑ k ∈ range (Fintype.card ι / 2 + 1),
        Q.shadowCoeff (Fintype.card ι - 2 * k) * (k.choose r : ℝ) =
      ((8 : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ Fintype.card ι *
        coeff r ((1 - C 3 * X) * w1p ^ (Fintype.card ι + 1) * d1p ^ (2 * r) * w1m ^ (r + 1)) := by
  set N := Fintype.card ι
  set K : ℝ⟦X⟧ := (1 - C 3 * X) * w1p ^ (N + 1) * d1p ^ (2 * r) * w1m ^ (r + 1)
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have hterm : ∀ k ∈ range (N / 2 + 1),
      Q.shadowCoeff (N - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) =
        ((8 : ℝ) ^ r)⁻¹ * coeff r ((C (Q.shadowCoeff (N - 2 * k)) *
          (1 - C 3 * X) ^ (2 * k) * d1p ^ (N - 2 * k)) * K) := by
    intro k hk
    rw [choose_eq_coeff_subst_selfDual N k r (by have := mem_range.1 hk; omega)]
    rw [show (C (Q.shadowCoeff (N - 2 * k)) * (1 - C 3 * X) ^ (2 * k) * d1p ^ (N - 2 * k)) * K =
      C (Q.shadowCoeff (N - 2 * k)) *
        (((1 - C 3 * X) ^ (2 * k) * d1p ^ (N - 2 * k)) * K) by ring, coeff_C_mul]
    ring
  have hLHS : (-1 : ℝ) ^ r * ∑ k ∈ range (N / 2 + 1), Q.shadowCoeff (N - 2 * k) * (k.choose r : ℝ) =
      ∑ k ∈ range (N / 2 + 1), Q.shadowCoeff (N - 2 * k) * ((-1 : ℝ) ^ r * (k.choose r : ℝ)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hLHS, sum_congr rfl hterm, ← mul_sum, ← map_sum, ← sum_mul,
    Q.shadow_selfDual_powerSeries_eq hK, mul_assoc (C ((2 : ℝ) ^ N)), coeff_C_mul, mul_assoc]
  congr 1
  rw [sum_mul, map_sum, Finset.sum_eq_single 0]
  · simp [Q.weightCoeff_zero hQ]
  · intro j _ hj0
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hjr
    · rw [(hp j (Nat.pos_of_ne_zero hj0) (by omega)).1, zero_mul]
    · rw [mul_zero]
  · intro h0; exact absurd (mem_range.2 (Nat.succ_pos N)) h0

/-- For any pure `((6m + 5, 1, 2m + 3))` qubit quantum code, the shadow coefficients
`Sh_1, Sh_3, …, Sh_{2m + 1}` vanish (in fact `Sh_j = 0` for all `j ≤ 2m + 1`). -/
theorem shadowCoeff_eq_zero_of_isPure_six_mul_add_five (m : ℕ)
    (hn : Fintype.card ι = 6 * m + 5) (hK : finrank ℂ Q = 1) (hp : Q.IsPure (2 * m + 3)) :
    ∀ j ≤ 2 * m + 1, Q.shadowCoeff j = 0 := by
  have hsum := Q.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK hp
    (r := 2 * m + 2) (by omega)
  rw [hn, show (6 * m + 5) / 2 + 1 = 3 * m + 3 by omega,
    Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul, coeff_kernel_five_even_eq_zero m, mul_zero] at hsum
  intro j hj
  by_cases hpar : j % 2 = (6 * m + 5) % 2
  · set k := (6 * m + 5 - j) / 2
    have hk_mem : k ∈ range (3 * m + 3) := mem_range.2 (by omega)
    have hterm0 : Q.shadowCoeff (6 * m + 5 - 2 * k) * (k.choose (2 * m + 2) : ℝ) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (Q.shadowCoeff_nonneg _) (Nat.cast_nonneg _)).1 hsum k hk_mem
    have hchoose_pos : (0 : ℝ) < (k.choose (2 * m + 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 * m + 2 ≤ k by omega)
    have h0 := (mul_eq_zero.1 hterm0).resolve_right hchoose_pos.ne'
    rwa [show 6 * m + 5 - 2 * k = j by omega] at h0
  · exact Q.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK (by omega)

/-- **Rains' Theorem 14 for every qubit code** (E. M. Rains, *Quantum shadow enumerators*,
quant-ph/9611001, v2; IEEE Trans. Inform. Theory 45 (1999), 2361–2366, Theorem 14):

> If a `((6m + l, 1, d))` exists with `0 ≤ l ≤ 5`, then `d ≤ 2m + 2` for `l < 5`, and
> `d ≤ 2m + 3` for `l = 5`.

Holds for every `m ≥ 0`, `0 ≤ l ≤ 5` with `1 ≤ 6m + l`, and every one-dimensional qubit quantum
code `Q` of pure distance `d` (`Q.IsPure d`), additive or nonadditive (no integrality
assumption). -/
theorem rains_theorem_fourteen (m l d : ℕ) (hl : l ≤ 5) (hN : 1 ≤ 6 * m + l)
    (hn : Fintype.card ι = 6 * m + l) (hK : finrank ℂ Q = 1) (hp : Q.IsPure d) :
    (l < 5 → d ≤ 2 * m + 2) ∧ (l = 5 → d ≤ 2 * m + 3) := by
  constructor
  · intro hl5
    by_contra hgt
    have hr : 2 * m + 2 < d := by omega
    have hmom := Q.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK hp hr
    rw [hn, Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul, kernel_lt_five m l (by omega)] at hmom
    have hLHS_nonneg : 0 ≤ ∑ k ∈ range ((6 * m + l) / 2 + 1),
        Q.shadowCoeff (6 * m + l - 2 * k) * (k.choose (2 * m + 2) : ℝ) :=
      sum_nonneg fun _ _ => mul_nonneg (Q.shadowCoeff_nonneg _) (Nat.cast_nonneg _)
    have hRHS_neg : ((8 : ℝ) ^ (2 * m + 2))⁻¹ * (2 : ℝ) ^ (6 * m + l) *
        coeff (2 * m + 2) (((1 - C 3 * X) * d1p ^ (6 - l)) * E (2 * m + 2)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (coeff_kernel_lt_five_neg m l (by omega) hN)
    linarith
  · rintro rfl
    by_contra hgt
    have hd3 : 2 * m + 3 < d := by omega
    have hp3 : Q.IsPure (2 * m + 3) := fun j hj0 hjd => hp j hj0 (by omega)
    have hSh0 := Q.shadowCoeff_eq_zero_of_isPure_six_mul_add_five m hn hK hp3
    have hmom := Q.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK hp hd3
    rw [hn, show (6 * m + 5) / 2 + 1 = 3 * m + 3 by omega,
      Odd.neg_one_pow ⟨m + 1, by ring⟩] at hmom
    have hLHS_zero : ∑ k ∈ range (3 * m + 3),
        Q.shadowCoeff (6 * m + 5 - 2 * k) * (k.choose (2 * m + 3) : ℝ) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk_lt : k < 3 * m + 3 := mem_range.1 hk
      by_cases hk2 : k < 2 * m + 3
      · rw [Nat.choose_eq_zero_of_lt hk2]; simp
      · rw [hSh0 (6 * m + 5 - 2 * k) (by omega), zero_mul]
    rw [hLHS_zero, mul_zero] at hmom
    have hRHS_neg : ((8 : ℝ) ^ (2 * m + 3))⁻¹ * (2 : ℝ) ^ (6 * m + 5) *
        coeff (2 * m + 3) ((1 - C 3 * X) * w1p ^ (6 * m + 5 + 1) * d1p ^ (2 * (2 * m + 3)) *
          w1m ^ (2 * m + 3 + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (coeff_kernel_five_odd_neg m)
    linarith

/-- For any `K = 1` quantum code `Q`, `2ⁿ (1 − Sh_0) = ∑_{i ≤ n} (1 − (−1)^i) A_i`, hence
`Sh_0 ≤ 1`, with equality if and only if `A_i = 0` for all odd `i`. -/
theorem two_pow_mul_one_sub_shadowCoeff_zero_of_finrank_eq_one (hK : finrank ℂ Q = 1) :
    (2 : ℝ) ^ Fintype.card ι * (1 - Q.shadowCoeff 0) =
      ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i := by
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have hB := Q.macWilliams 0
  have hS := Q.shadow_macWilliams 0
  rw [Q.dualWeightCoeff_zero hQ, mul_one, hK, Nat.cast_one, one_mul] at hB
  rw [hK, Nat.cast_one, one_mul] at hS
  have hk0 : ∀ i, (krawtchouk 3 (Fintype.card ι) 0 i : ℝ) = 1 := fun i => by simp [krawtchouk]
  simp_rw [hk0, mul_one] at hB hS
  have hsub : ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i =
      (∑ i ∈ range (Fintype.card ι + 1), Q.weightCoeff i) -
        ∑ i ∈ range (Fintype.card ι + 1), (-1 : ℝ) ^ i * Q.weightCoeff i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hsub]
  linear_combination hB - hS

/-- **Extremal `((6m, 1, 2m + 2))` self-dual quantum codes are Type II (even)** (Rains,
*Shadow bounds for self-dual codes*, IEEE Trans. Inform. Theory 44 (1998), 134–139;
quant-ph/9611001, Theorem 14): for every `m ≥ 1`, every pure `((6m, 1, 2m + 2))` qubit quantum
code `Q` (additive or nonadditive, including the `((6, 1, 4))` hexacode, `((12, 1, 6))`
dodecacode, `((18, 1, 8))`, `((24, 1, 10))`, …) has `A_i = 0` for every odd `i`, and
`Sh_j = A_j` for every `j`. -/
theorem even_and_shadow_eq_of_isPure_six_mul (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m) (hK : finrank ℂ Q = 1) (hp : Q.IsPure (2 * m + 2)) :
    (∀ i, Odd i → Q.weightCoeff i = 0) ∧ (∀ j, Q.shadowCoeff j = Q.weightCoeff j) := by
  have hev := Q.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK hp (r := 2 * m) (by omega)
  have hodd := Q.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK hp
    (r := 2 * m + 1) (by omega)
  rw [hn, show 6 * m / 2 + 1 = 3 * m + 1 by omega, Even.neg_one_pow ⟨m, by ring⟩, one_mul,
    coeff_kernel_six_mul_even m] at hev
  rw [hn, show 6 * m / 2 + 1 = 3 * m + 1 by omega, Odd.neg_one_pow ⟨m, by ring⟩,
    coeff_kernel_six_mul_odd m hm] at hodd
  have hc1 : ((8 : ℝ) ^ (2 * m))⁻¹ * (2 : ℝ) ^ (6 * m) = 1 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * (2 * m) = 6 * m by ring,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  have hc2 : ((8 : ℝ) ^ (2 * m + 1))⁻¹ * (2 : ℝ) ^ (6 * m) = 1 / 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * (2 * m + 1) = 6 * m + 3 by ring,
      pow_add, mul_inv, mul_comm ((2 : ℝ) ^ (6 * m))⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    norm_num
  rw [hc1, one_mul] at hev
  rw [hc2] at hodd
  have hodd' : ∑ k ∈ range (3 * m + 1),
      Q.shadowCoeff (6 * m - 2 * k) * (k.choose (2 * m + 1) : ℝ) =
      ((3 * m).choose (2 * m + 1) : ℝ) := by linarith
  -- `(2m + 1) * C(k, 2m + 1) - (m - 1) * C(k, 2m) = (k - (3m - 1)) * C(k, 2m)`
  have hwt : ∀ k : ℕ, (2 * m + 1 : ℝ) * (k.choose (2 * m + 1) : ℝ) -
      ((m : ℝ) - 1) * (k.choose (2 * m) : ℝ) =
      ((k : ℝ) - (3 * m - 1)) * (k.choose (2 * m) : ℝ) := by
    intro k
    by_cases hk : 2 * m ≤ k
    · have hN := Nat.choose_succ_right_eq k (2 * m)
      have hR : (k.choose (2 * m + 1) : ℝ) * (2 * m + 1 : ℝ) =
          (k.choose (2 * m) : ℝ) * ((k - 2 * m : ℕ) : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub hk] at hR; push_cast at hR; linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * m + 1),
        Nat.choose_eq_zero_of_lt (by omega : k < 2 * m)]; simp
  have hcomb : ∑ k ∈ range (3 * m + 1),
      Q.shadowCoeff (6 * m - 2 * k) * (((k : ℝ) - (3 * m - 1)) * (k.choose (2 * m) : ℝ)) =
      ((3 * m).choose (2 * m) : ℝ) := by
    have hL : ∑ k ∈ range (3 * m + 1),
        Q.shadowCoeff (6 * m - 2 * k) * (((k : ℝ) - (3 * m - 1)) * (k.choose (2 * m) : ℝ)) =
        (2 * m + 1 : ℝ) * (∑ k ∈ range (3 * m + 1),
            Q.shadowCoeff (6 * m - 2 * k) * (k.choose (2 * m + 1) : ℝ)) -
          ((m : ℝ) - 1) * (∑ k ∈ range (3 * m + 1),
            Q.shadowCoeff (6 * m - 2 * k) * (k.choose (2 * m) : ℝ)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      linear_combination Q.shadowCoeff (6 * m - 2 * k) * (hwt k).symm
    rw [hL, hodd', hev]
    have h3m := hwt (3 * m)
    push_cast at h3m
    linarith
  -- Split off `k = 3m` (`Sh_0`), rest is nonpositive, and `Sh_0 ≤ 1`
  set C0 : ℝ := ((3 * m).choose (2 * m) : ℝ)
  have hC0_pos : 0 < C0 := by
    change (0 : ℝ) < ((3 * m).choose (2 * m) : ℝ)
    exact_mod_cast Nat.choose_pos (show 2 * m ≤ 3 * m by omega)
  rw [sum_range_succ, show 6 * m - 2 * (3 * m) = 0 by omega] at hcomb
  have hrest_nonpos : ∑ k ∈ range (3 * m),
      Q.shadowCoeff (6 * m - 2 * k) * (((k : ℝ) - (3 * m - 1)) * (k.choose (2 * m) : ℝ)) ≤ 0 := by
    refine sum_nonpos fun k hk => ?_
    have hk_le : (k : ℝ) ≤ 3 * m - 1 := by
      have : k ≤ 3 * m - 1 := by have := mem_range.1 hk; omega
      have h' : (k : ℝ) ≤ ((3 * m - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (show 1 ≤ 3 * m by omega)] at h'; push_cast at h'; exact h'
    exact mul_nonpos_of_nonneg_of_nonpos (Q.shadowCoeff_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  have hS0_le : Q.shadowCoeff 0 ≤ 1 := by
    have h := Q.two_pow_mul_one_sub_shadowCoeff_zero_of_finrank_eq_one hK
    have hnn : 0 ≤ ∑ i ∈ range (Fintype.card ι + 1), (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i := by
      refine sum_nonneg fun i _ => mul_nonneg ?_ (Q.weightCoeff_nonneg i)
      rcases Nat.even_or_odd i with hi | hi
      · rw [Even.neg_one_pow hi]; norm_num
      · rw [Odd.neg_one_pow hi]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    nlinarith
  have htop : Q.shadowCoeff 0 * (((3 * m : ℕ) : ℝ) - (3 * m - 1)) * C0 = C0 * Q.shadowCoeff 0 := by
    push_cast; ring
  have hS0_eq : Q.shadowCoeff 0 = 1 := by
    have h1 : Q.shadowCoeff 0 * ((((3 * m : ℕ) : ℝ) - (3 * m - 1)) * C0) =
        C0 * Q.shadowCoeff 0 := by push_cast; ring
    change _ + Q.shadowCoeff 0 * ((((3 * m : ℕ) : ℝ) - (3 * m - 1)) * C0) = C0 at hcomb
    rw [h1] at hcomb
    nlinarith
  have heven : ∀ i, Odd i → Q.weightCoeff i = 0 := by
    intro i hi
    by_cases hile : i ≤ Fintype.card ι
    · have hsum0 := Q.two_pow_mul_one_sub_shadowCoeff_zero_of_finrank_eq_one hK
      rw [hS0_eq, sub_self, mul_zero] at hsum0
      have hterm0 : (1 - (-1 : ℝ) ^ i) * Q.weightCoeff i = 0 :=
        (sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (by
          rcases Nat.even_or_odd r with hr | hr
          · rw [Even.neg_one_pow hr]; norm_num
          · rw [Odd.neg_one_pow hr]; norm_num) (Q.weightCoeff_nonneg r)).1
          hsum0.symm i (mem_range.2 (Nat.lt_succ_of_le hile))
      rw [Odd.neg_one_pow hi] at hterm0; linarith
    · exact Q.weightCoeff_eq_zero_of_card_lt (by omega)
  have hSA : ∀ j, Q.shadowCoeff j = Q.weightCoeff j := by
    intro j
    rw [← Q.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK j]
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℝ) ≠ 0))
    rw [Q.shadow_macWilliams j, Q.macWilliams j]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd i with hi | hi
    · rw [Even.neg_one_pow hi, one_mul]
    · rw [heven i hi, mul_zero, zero_mul]
  exact ⟨heven, hSA⟩

/-- **Uniqueness of extremal `((6m, 1, 2m + 2))` self-dual enumerators** for every `m ≥ 1`:
any two pure `((6m, 1, 2m + 2))` qubit quantum codes (additive or nonadditive) have identical
weight enumerator `A_j`, dual weight enumerator `B_j`, and shadow enumerator `Sh_j` for every
`j`. -/
theorem enumerators_eq_of_isPure_six_mul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Q₁ : QCode (ι₁ → F2)) (Q₂ : QCode (ι₂ → F2)) (m : ℕ) (hm : 1 ≤ m)
    (hn₁ : Fintype.card ι₁ = 6 * m) (hn₂ : Fintype.card ι₂ = 6 * m)
    (hK₁ : finrank ℂ Q₁ = 1) (hK₂ : finrank ℂ Q₂ = 1)
    (hp₁ : Q₁.IsPure (2 * m + 2)) (hp₂ : Q₂.IsPure (2 * m + 2)) :
    (∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j) ∧
      (∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j) ∧
      (∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j) := by
  obtain ⟨_, hSA₁⟩ := Q₁.even_and_shadow_eq_of_isPure_six_mul m hm hn₁ hK₁ hp₁
  obtain ⟨_, hSA₂⟩ := Q₂.even_and_shadow_eq_of_isPure_six_mul m hm hn₂ hK₂ hp₂
  have hQ₁ : Q₁ ≠ ⊥ := (finrank_pos_iff Q₁).1 (by omega)
  have hQ₂ : Q₂ ≠ ⊥ := (finrank_pos_iff Q₂).1 (by omega)
  let ΔS : ℕ → ℝ := fun k => Q₁.shadowCoeff (6 * m - 2 * k) - Q₂.shadowCoeff (6 * m - 2 * k)
  have hΔS_hi : ∀ k, 2 * m ≤ k → k ≤ 3 * m → ΔS k = 0 := by
    intro k hk1 hk2
    dsimp [ΔS]
    rw [hSA₁, hSA₂]
    rcases Nat.eq_zero_or_pos (6 * m - 2 * k) with h0 | hpos
    · rw [h0, Q₁.weightCoeff_zero hQ₁, Q₂.weightCoeff_zero hQ₂, sub_self]
    · rw [(hp₁ _ hpos (by omega)).1, (hp₂ _ hpos (by omega)).1, sub_self]
  have hsys : ∀ r < 2 * m, ∑ k ∈ range (2 * m), ΔS k * (k.choose r : ℝ) = 0 := by
    intro r hr
    have h1 := Q₁.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK₁ hp₁ (r := r) (by omega)
    have h2 := Q₂.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK₂ hp₂ (r := r) (by omega)
    rw [hn₁, show 6 * m / 2 + 1 = 3 * m + 1 by omega] at h1
    rw [hn₂, show 6 * m / 2 + 1 = 3 * m + 1 by omega] at h2
    have heq := mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0)) (h1.trans h2.symm)
    have hsub : ∑ k ∈ range (3 * m + 1), ΔS k * (k.choose r : ℝ) = 0 := by
      have : ∑ k ∈ range (3 * m + 1), ΔS k * (k.choose r : ℝ) =
          (∑ k ∈ range (3 * m + 1), Q₁.shadowCoeff (6 * m - 2 * k) * (k.choose r : ℝ)) -
          (∑ k ∈ range (3 * m + 1), Q₂.shadowCoeff (6 * m - 2 * k) * (k.choose r : ℝ)) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by dsimp [ΔS]; ring
      rw [this, heq, sub_self]
    rw [← hsub]
    refine Finset.sum_subset (Finset.range_mono (show 2 * m ≤ 3 * m + 1 by omega)) ?_
    intro k hk1 hk2
    rw [mem_range] at hk1 hk2
    rw [hΔS_hi k (by omega) (by omega), zero_mul]
  -- Downward induction on upper-triangular binomial system
  have hΔS_lo : ∀ k < 2 * m, ΔS k = 0 := by
    suffices hdown : ∀ d < 2 * m, ΔS (2 * m - 1 - d) = 0 by
      intro k hk
      simpa [show 2 * m - 1 - (2 * m - 1 - k) = k by omega] using hdown (2 * m - 1 - k) (by omega)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      have hsum := hsys (2 * m - 1 - d) (by omega)
      rw [Finset.sum_eq_single (2 * m - 1 - d)] at hsum
      · simpa [Nat.choose_self] using hsum
      · intro k hk hne
        have hkN : k < 2 * m := mem_range.1 hk
        by_cases hlt : k < 2 * m - 1 - d
        · rw [Nat.choose_eq_zero_of_lt hlt]; simp
        · have hk0 : ΔS k = 0 := by
            simpa [show 2 * m - 1 - (2 * m - 1 - k) = k by omega] using
              ih (2 * m - 1 - k) (by omega) (by omega)
          rw [hk0, zero_mul]
      · intro hnot; exact absurd (mem_range.2 (by omega)) hnot
  have hSeq : ∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j := by
    intro j
    by_cases hj : j ≤ 6 * m
    · by_cases hpar : j % 2 = 0
      · set k := (6 * m - j) / 2
        have hk : k ≤ 3 * m := by omega
        have h0 : ΔS k = 0 := by
          by_cases hk2 : k < 2 * m
          · exact hΔS_lo k hk2
          · exact hΔS_hi k (by omega) hk
        have := sub_eq_zero.1 h0
        rwa [show 6 * m - 2 * k = j by omega] at this
      · rw [Q₁.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK₁ (by omega),
          Q₂.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK₂ (by omega)]
    · rw [Q₁.shadowCoeff_eq_zero_of_card_lt (by omega),
        Q₂.shadowCoeff_eq_zero_of_card_lt (by omega)]
  have hAeq : ∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j := fun j => by
    rw [← hSA₁ j, ← hSA₂ j, hSeq j]
  have hBeq : ∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j := fun j => by
    rw [Q₁.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK₁ j,
      Q₂.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK₂ j, hAeq j]
  exact ⟨hAeq, hBeq, hSeq⟩

/-- **Uniqueness of extremal `((6m + 5, 1, 2m + 3))` self-dual enumerators** for every `m ≥ 0`:
any two pure `((6m + 5, 1, 2m + 3))` qubit quantum codes (additive or nonadditive, including
`((5, 1, 3))`, `((11, 1, 5))`, `((17, 1, 7))`, `((23, 1, 9))`, …) have identical weight
enumerator `A_j`, dual weight enumerator `B_j`, and shadow enumerator `Sh_j` for every `j`. -/
theorem enumerators_eq_of_isPure_six_mul_add_five {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (Q₁ : QCode (ι₁ → F2)) (Q₂ : QCode (ι₂ → F2)) (m : ℕ)
    (hn₁ : Fintype.card ι₁ = 6 * m + 5) (hn₂ : Fintype.card ι₂ = 6 * m + 5)
    (hK₁ : finrank ℂ Q₁ = 1) (hK₂ : finrank ℂ Q₂ = 1)
    (hp₁ : Q₁.IsPure (2 * m + 3)) (hp₂ : Q₂.IsPure (2 * m + 3)) :
    (∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j) ∧
      (∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j) ∧
      (∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j) := by
  have hSh₁ := Q₁.shadowCoeff_eq_zero_of_isPure_six_mul_add_five m hn₁ hK₁ hp₁
  have hSh₂ := Q₂.shadowCoeff_eq_zero_of_isPure_six_mul_add_five m hn₂ hK₂ hp₂
  let ΔS : ℕ → ℝ := fun k =>
    Q₁.shadowCoeff (6 * m + 5 - 2 * k) - Q₂.shadowCoeff (6 * m + 5 - 2 * k)
  have hΔS_hi : ∀ k, 2 * m + 2 ≤ k → k ≤ 3 * m + 2 → ΔS k = 0 := by
    intro k hk1 hk2
    dsimp [ΔS]
    rw [hSh₁ (6 * m + 5 - 2 * k) (by omega), hSh₂ (6 * m + 5 - 2 * k) (by omega), sub_self]
  have hsys : ∀ r < 2 * m + 2, ∑ k ∈ range (2 * m + 2), ΔS k * (k.choose r : ℝ) = 0 := by
    intro r hr
    have h1 := Q₁.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK₁ hp₁ (r := r) (by omega)
    have h2 := Q₂.sum_shadowCoeff_choose_eq_of_isPure_finrank_eq_one hK₂ hp₂ (r := r) (by omega)
    rw [hn₁, show (6 * m + 5) / 2 + 1 = 3 * m + 3 by omega] at h1
    rw [hn₂, show (6 * m + 5) / 2 + 1 = 3 * m + 3 by omega] at h2
    have heq := mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0)) (h1.trans h2.symm)
    have hsub : ∑ k ∈ range (3 * m + 3), ΔS k * (k.choose r : ℝ) = 0 := by
      have : ∑ k ∈ range (3 * m + 3), ΔS k * (k.choose r : ℝ) =
          (∑ k ∈ range (3 * m + 3), Q₁.shadowCoeff (6 * m + 5 - 2 * k) * (k.choose r : ℝ)) -
          (∑ k ∈ range (3 * m + 3), Q₂.shadowCoeff (6 * m + 5 - 2 * k) * (k.choose r : ℝ)) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by dsimp [ΔS]; ring
      rw [this, heq, sub_self]
    rw [← hsub]
    refine Finset.sum_subset (Finset.range_mono (show 2 * m + 2 ≤ 3 * m + 3 by omega)) ?_
    intro k hk1 hk2
    rw [mem_range] at hk1 hk2
    rw [hΔS_hi k (by omega) (by omega), zero_mul]
  have hΔS_lo : ∀ k < 2 * m + 2, ΔS k = 0 := by
    suffices hdown : ∀ d < 2 * m + 2, ΔS (2 * m + 1 - d) = 0 by
      intro k hk
      simpa [show 2 * m + 1 - (2 * m + 1 - k) = k by omega] using
        hdown (2 * m + 1 - k) (by omega)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      have hsum := hsys (2 * m + 1 - d) (by omega)
      rw [Finset.sum_eq_single (2 * m + 1 - d)] at hsum
      · simpa [Nat.choose_self] using hsum
      · intro k hk hne
        have hkN : k < 2 * m + 2 := mem_range.1 hk
        by_cases hlt : k < 2 * m + 1 - d
        · rw [Nat.choose_eq_zero_of_lt hlt]; simp
        · have hk0 : ΔS k = 0 := by
            simpa [show 2 * m + 1 - (2 * m + 1 - k) = k by omega] using
              ih (2 * m + 1 - k) (by omega) (by omega)
          rw [hk0, zero_mul]
      · intro hnot; exact absurd (mem_range.2 (by omega)) hnot
  have hSeq : ∀ j, Q₁.shadowCoeff j = Q₂.shadowCoeff j := by
    intro j
    by_cases hj : j ≤ 6 * m + 5
    · by_cases hpar : j % 2 = 1
      · set k := (6 * m + 5 - j) / 2
        have hk : k ≤ 3 * m + 2 := by omega
        have h0 : ΔS k = 0 := by
          by_cases hk2 : k < 2 * m + 2
          · exact hΔS_lo k hk2
          · exact hΔS_hi k (by omega) hk
        have := sub_eq_zero.1 h0
        rwa [show 6 * m + 5 - 2 * k = j by omega] at this
      · rw [Q₁.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK₁ (by omega),
          Q₂.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK₂ (by omega)]
    · rw [Q₁.shadowCoeff_eq_zero_of_card_lt (by omega),
        Q₂.shadowCoeff_eq_zero_of_card_lt (by omega)]
  have hps1 := Q₁.shadow_selfDual_powerSeries_eq hK₁
  have hps2 := Q₂.shadow_selfDual_powerSeries_eq hK₂
  rw [hn₁] at hps1
  rw [hn₂] at hps2
  have hpsL : ∑ k ∈ range ((6 * m + 5) / 2 + 1),
        C (Q₁.shadowCoeff (6 * m + 5 - 2 * k)) * (1 - C 3 * X) ^ (2 * k) *
          d1p ^ (6 * m + 5 - 2 * k) =
      ∑ k ∈ range ((6 * m + 5) / 2 + 1),
        C (Q₂.shadowCoeff (6 * m + 5 - 2 * k)) * (1 - C 3 * X) ^ (2 * k) *
          d1p ^ (6 * m + 5 - 2 * k) :=
    sum_congr rfl fun k _ => by rw [hSeq]
  have hpsR := hps1.symm.trans (hpsL.trans hps2)
  have hAeq : ∀ j, Q₁.weightCoeff j = Q₂.weightCoeff j := by
    intro j
    by_cases hj : j ≤ 6 * m + 5
    · have hc := congrArg (coeff j) hpsR
      simp only [coeff_C_mul, map_sum, coeff_X_pow, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_range, Nat.lt_succ_of_le hj, ↓reduceIte] at hc
      exact mul_left_cancel₀ (pow_ne_zero (6 * m + 5) two_ne_zero) hc
    · rw [Q₁.weightCoeff_eq_zero_of_card_lt (by omega),
        Q₂.weightCoeff_eq_zero_of_card_lt (by omega)]
  have hBeq : ∀ j, Q₁.dualWeightCoeff j = Q₂.dualWeightCoeff j := fun j => by
    rw [Q₁.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK₁ j,
      Q₂.dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK₂ j, hAeq j]
  exact ⟨hAeq, hBeq, hSeq⟩

end QCode

/-! ### Part 3: Stabilizer-state specialization of Rains' Theorem 14 -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- **Rains' Theorem 14 for self-dual stabilizer states (`[[6m + l, 0, d]]`)** (Rains,
quant-ph/9611001, Theorem 14): if `S` is a self-dual stabilizer code (`S.numLogical = 0`) on
`n = 6m + l ≥ 1` qubits (`0 ≤ l ≤ 5`) whose nonzero stabilizer elements all have weight at least
`d`, then `d ≤ 2m + 2` for `l < 5` and `d ≤ 2m + 3` for `l = 5`. -/
theorem rains_theorem_fourteen (S : StabCode ι) (m l d : ℕ) (hl : l ≤ 5) (hN : 1 ≤ 6 * m + l)
    (hn : Fintype.card ι = 6 * m + l) (hk : S.numLogical = 0)
    (hd : ∀ v ∈ S.hat, v ≠ 0 → d ≤ Symp.weight v) :
    (l < 5 → d ≤ 2 * m + 2) ∧ (l = 5 → d ≤ 2 * m + 3) := by
  classical
  have hK : finrank ℂ S.codeSpace = 1 := by rw [S.finrank_codeSpace, hk, pow_zero]
  have hSselfDual : Symp.dual S.hat = S.hat := by
    refine Symp.isSelfDual_iff.1 (Symp.isSelfDual_iff_finrank.2 ⟨S.isIsotropic_hat, ?_⟩)
    have := S.rank_add_numLogical; rw [rank] at this; omega
  have hp : S.codeSpace.IsPure d := by
    rw [S.isPure_codeSpace_iff]
    intro j hj0 hjd
    have hA0 : S.weightCount j = 0 := by
      rw [weightCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv, hwt⟩
      have hv0 : v ≠ 0 := fun h => by rw [h, Symp.weight_zero] at hwt; omega
      have := hd v hv hv0
      omega
    exact ⟨hA0, by rw [dualWeightCount, hSselfDual]; exact hA0⟩
  exact S.codeSpace.rains_theorem_fourteen m l d hl hN hn hK hp

/-- **Every extremal `[[6m, 0, 2m + 2]]` self-dual stabilizer state is Type II (even)**
(`m ≥ 1`): every stabilizer element has even weight. -/
theorem even_of_selfDual_six_mul (S : StabCode ι) (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m) (hk : S.numLogical = 0)
    (hd : ∀ v ∈ S.hat, v ≠ 0 → 2 * m + 2 ≤ Symp.weight v) :
    ∀ P ∈ S, Even P.weight := by
  classical
  have hK : finrank ℂ S.codeSpace = 1 := by rw [S.finrank_codeSpace, hk, pow_zero]
  have hSselfDual : Symp.dual S.hat = S.hat := by
    refine Symp.isSelfDual_iff.1 (Symp.isSelfDual_iff_finrank.2 ⟨S.isIsotropic_hat, ?_⟩)
    have := S.rank_add_numLogical; rw [rank] at this; omega
  have hp : S.codeSpace.IsPure (2 * m + 2) := by
    rw [S.isPure_codeSpace_iff]
    intro j hj0 hjd
    have hA0 : S.weightCount j = 0 := by
      rw [weightCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv, hwt⟩
      have hv0 : v ≠ 0 := fun h => by rw [h, Symp.weight_zero] at hwt; omega
      have := hd v hv hv0
      omega
    exact ⟨hA0, by rw [dualWeightCount, hSselfDual]; exact hA0⟩
  obtain ⟨hevenQ, _⟩ := S.codeSpace.even_and_shadow_eq_of_isPure_six_mul m hm hn hK hp
  intro P hP
  by_contra hnot
  have hodd : Odd P.weight := Nat.not_even_iff_odd.1 hnot
  have h0 : S.weightCount P.weight = 0 := by
    have hq := hevenQ P.weight hodd
    rw [S.weightCoeff_codeSpace] at hq
    exact_mod_cast hq
  have hpos : 0 < S.weightCount P.weight := by
    rw [weightCount]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨P.toSymp, toSymp_mem_hat hP, rfl⟩
  omega

/-- **Converse of Rains' Theorem 15 "Moreover" for every `m ≥ 1` and every stabilizer code**:
if `C` is a self-dual `[[6m − 1, 0, 2m + 1]]` stabilizer code (`C.numLogical = 0`, every nonzero
`v ∈ C.hat` has weight `≥ 2m + 1`), and `S` is its even-weight subcode
(`P ∈ S ↔ P ∈ C ∧ Even P.weight`), then `S` is a `[[6m − 1, 1, 2m + 1]]` stabilizer code
(`S.numLogical = 1` and `S.DistGE (2 * m + 1)`). -/
theorem evenSubcode_distGE_of_selfDual_six_mul_sub_one (S C : StabCode ι) (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hCk : C.numLogical = 0)
    (hCd : ∀ v ∈ C.hat, v ≠ 0 → 2 * m + 1 ≤ Symp.weight v)
    (hEvenSub : ∀ P : Pauli ι, P ∈ S ↔ P ∈ C ∧ Even P.weight) :
    S.numLogical = 1 ∧ S.DistGE (2 * m + 1) := by
  classical
  have hn' : Fintype.card ι = 6 * (m - 1) + 5 := by omega
  have hK : finrank ℂ C.codeSpace = 1 := by rw [C.finrank_codeSpace, hCk, pow_zero]
  have hCselfDual : Symp.dual C.hat = C.hat := by
    refine Symp.isSelfDual_iff.1 (Symp.isSelfDual_iff_finrank.2 ⟨C.isIsotropic_hat, ?_⟩)
    have := C.rank_add_numLogical; rw [rank] at this; omega
  have hCpure : C.codeSpace.IsPure (2 * (m - 1) + 3) := by
    rw [C.isPure_codeSpace_iff]
    intro j hj0 hjd
    have hA0 : C.weightCount j = 0 := by
      rw [weightCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv, hwt⟩
      have hv0 : v ≠ 0 := fun h => by rw [h, Symp.weight_zero] at hwt; omega
      have := hCd v hv hv0
      omega
    exact ⟨hA0, by rw [dualWeightCount, hCselfDual]; exact hA0⟩
  have hShZero : ∀ j ≤ 2 * m, C.shadowCount j = 0 := by
    intro j hj
    have hq : C.codeSpace.shadowCoeff j = 0 := by
      by_cases hj1 : j ≤ 2 * (m - 1) + 1
      · exact C.codeSpace.shadowCoeff_eq_zero_of_isPure_six_mul_add_five (m - 1) hn' hK hCpure j hj1
      · exact C.codeSpace.shadowCoeff_eq_zero_of_parity_of_finrank_eq_one hK (by omega)
    rw [C.shadowCoeff_codeSpace] at hq
    exact_mod_cast hq
  -- `S.hat = ker (Symp.weightMod2Linear C.isIsotropic_hat)`
  have hShat : S.hat =
      (LinearMap.ker (Symp.weightMod2Linear C.isIsotropic_hat)).map C.hat.subtype := by
    ext v
    simp only [mem_hat, Submodule.mem_map, LinearMap.mem_ker, Symp.weightMod2Linear_apply,
      Submodule.coe_subtype, Symp.weightMod2_eq_zero_iff_even]
    constructor
    · rintro ⟨P, hPS, rfl⟩
      obtain ⟨hPC, hPeven⟩ := (hEvenSub P).1 hPS
      exact ⟨⟨P.toSymp, toSymp_mem_hat hPC⟩, hPeven, rfl⟩
    · rintro ⟨⟨w, hw⟩, hweven, rfl⟩
      obtain ⟨P, hPC, rfl⟩ := mem_hat.1 hw
      exact ⟨P, (hEvenSub P).2 ⟨hPC, hweven⟩, rfl⟩
  -- Since `C` has odd length, `C.shadowCount 0 = 0`, so `C.hat` contains an odd-weight vector
  have hnotAllEven : ∃ x ∈ C.hat, Odd (Symp.weight x) := by
    by_contra h
    push Not at h
    have h0mem : (0 : Symp ι F2) ∈ C.shadow := by
      rw [StabCode.mem_shadow_iff_weightMod2]
      intro w hw
      rw [map_zero, LinearMap.zero_apply, Symp.weightMod2_eq_zero_iff_even.2 (h w hw)]
    have hpos : 0 < C.shadowCount 0 := by
      rw [shadowCount]
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨0, h0mem, Symp.weight_zero⟩
    have := hShZero 0 (Nat.zero_le _)
    omega
  obtain ⟨x, hxC, hxOdd⟩ := hnotAllEven
  have hsurj : Function.Surjective (Symp.weightMod2Linear C.isIsotropic_hat) := by
    intro c
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨⟨x, hxC⟩, Symp.weightMod2_eq_one_iff_odd.2 hxOdd⟩
  have hSrank : S.rank + 1 = C.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Symp.weightMod2Linear C.isIsotropic_hat)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h1
    have hker_eq : finrank F2 S.hat =
        finrank F2 (LinearMap.ker (Symp.weightMod2Linear C.isIsotropic_hat)) := by
      rw [hShat, (Submodule.equivMapOfInjective C.hat.subtype Subtype.val_injective _).finrank_eq]
    rw [rank, rank, hker_eq]; omega
  have hSk1 : S.numLogical = 1 := by
    have hC := C.rank_add_numLogical
    have hS := S.rank_add_numLogical
    omega
  -- Every `v ∈ Symp.dual S.hat \ S.hat` lies either in `C.hat \ {0}` or in `C.shadow`
  have hSdist : S.DistGE (2 * m + 1) := by
    rw [distGE_iff_symp]
    intro v hvDual hwt
    by_contra hvNotS
    by_cases hvC : v ∈ C.hat
    · have hv0 : v ≠ 0 := fun h => hvNotS (h ▸ zero_mem _)
      have := hCd v hvC hv0
      omega
    · -- Show `v ∈ C.shadow`
      have hCsplit : ∀ w ∈ C.hat, w ∈ S.hat ∨ w + x ∈ S.hat := by
        intro w hw
        have hSmem : ∀ u ∈ C.hat, u ∈ S.hat ↔ Even (Symp.weight u) := by
          intro u hu
          rw [hShat]
          simp only [Submodule.mem_map, LinearMap.mem_ker, Symp.weightMod2Linear_apply,
            Submodule.coe_subtype, Symp.weightMod2_eq_zero_iff_even]
          exact ⟨by rintro ⟨⟨_, _⟩, he, rfl⟩; exact he, fun he => ⟨⟨u, hu⟩, he, rfl⟩⟩
        by_cases hwe : Even (Symp.weight w)
        · exact Or.inl ((hSmem w hw).2 hwe)
        · refine Or.inr ((hSmem (w + x) (Submodule.add_mem _ hw hxC)).2 ?_)
          rw [← Symp.weightMod2_eq_zero_iff_even, Symp.weightMod2_add,
            Symp.weightMod2_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 hwe),
            Symp.weightMod2_eq_one_iff_odd.2 hxOdd,
            Symp.isIsotropic_iff.1 C.isIsotropic_hat w hw x hxC]
          decide
      have hvx : Symp.form v x = 1 := by
        have hne : Symp.form v x ≠ 0 := by
          intro h0
          have hvDualC : v ∈ Symp.dual C.hat := by
            rw [Symp.mem_dual]
            intro w hw
            rcases hCsplit w hw with hwS | hwxS
            · exact Symp.mem_dual.1 hvDual w hwS
            · have h1 := Symp.mem_dual.1 hvDual (w + x) hwxS
              rw [map_add, LinearMap.add_apply, Symp.form_comm x v, h0, add_zero] at h1
              exact h1
          exact hvC (hCselfDual ▸ hvDualC)
        have h01 : ∀ c : F2, c ≠ 0 → c = 1 := by decide
        exact h01 _ hne
      have hvShadow : v ∈ C.shadow := by
        rw [StabCode.mem_shadow_iff_weightMod2]
        intro w hw
        rcases hCsplit w hw with hwS | hwxS
        · have hwe : Even (Symp.weight w) := by
            rw [hShat] at hwS
            obtain ⟨⟨_, _⟩, he, rfl⟩ := Submodule.mem_map.1 hwS
            exact Symp.weightMod2_eq_zero_iff_even.1 he
          rw [Symp.weightMod2_eq_zero_iff_even.2 hwe, Symp.form_comm]
          exact Symp.mem_dual.1 hvDual w hwS
        · have hwxe : Even (Symp.weight (w + x)) := by
            rw [hShat] at hwxS
            obtain ⟨⟨_, _⟩, he, rfl⟩ := Submodule.mem_map.1 hwxS
            exact Symp.weightMod2_eq_zero_iff_even.1 he
          have hwo : Symp.weightMod2 w = 1 := by
            have h1 := Symp.weightMod2_eq_zero_iff_even.2 hwxe
            rw [Symp.weightMod2_add, Symp.weightMod2_eq_one_iff_odd.2 hxOdd,
              Symp.isIsotropic_iff.1 C.isIsotropic_hat w hw x hxC, add_zero] at h1
            generalize Symp.weightMod2 w = a at h1 ⊢; revert a h1; decide
          have hform : Symp.form v (w + x) = 0 := by
            rw [Symp.form_comm]; exact Symp.mem_dual.1 hvDual (w + x) hwxS
          rw [map_add, hvx] at hform
          rw [hwo]
          generalize Symp.form v w = b at hform ⊢; revert b hform; decide
      have hpos : 0 < C.shadowCount (Symp.weight v) := by
        rw [shadowCount]
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hvShadow, rfl⟩
      have := hShZero (Symp.weight v) (by omega)
      omega
  exact ⟨hSk1, hSdist⟩

/-- **Exact `↔` characterization of `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer codes** (Rains,
quant-ph/9611001, v2, Theorem 15, "Moreover" + converse): for every `m ≥ 1`, a qubit stabilizer
code `S` on `6m − 1` qubits has `k ≥ 1` and distance at least `2m + 1` if and only if `S` is
the even-weight subcode of a self-dual `[[6m − 1, 0, 2m + 1]]` stabilizer code `C`. -/
theorem distGE_iff_exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one (S : StabCode ι)
    (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) :
    (1 ≤ S.numLogical ∧ S.DistGE (2 * m + 1)) ↔
      ∃ C : StabCode ι,
        C.numLogical = 0 ∧
        (∀ v ∈ C.hat, v ≠ 0 → 2 * m + 1 ≤ Symp.weight v) ∧
        (∀ P : Pauli ι, P ∈ S ↔ P ∈ C ∧ Even P.weight) := by
  classical
  constructor
  · rintro ⟨hk, hd⟩
    obtain ⟨_, _, _, C, hCk, _, _, hCd, hEvenSub, _⟩ :=
      S.exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one m hm hn hk hd
    exact ⟨C, hCk, hCd, hEvenSub⟩
  · rintro ⟨C, hCk, hCd, hEvenSub⟩
    obtain ⟨hSk1, hSd⟩ :=
      S.evenSubcode_distGE_of_selfDual_six_mul_sub_one C m hm hn hCk hCd hEvenSub
    exact ⟨by omega, hSd⟩

end StabCode
