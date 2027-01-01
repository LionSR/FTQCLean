/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockReduction
import FTQCLean.FT.Threshold.AGP.Malignant.SwitchCount

/-!
# The rate of an exRec, and of the switch exRec

The level reduction of an exRec with `n` locations, `K` malignant pairs and `m` verified ancillas
of at most `50` locations each, with `N` attempts per ancilla, turns noise of rate `q` into noise of
rate `(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on the simulated location (Gottesman,
eq. (14.33); `AGP.OneBlock.Cert.levelReduces`, `PSDag.PSFT.levelReduces_attempts`). This file
bounds this rate by `B q²` below any threshold `t` (`AGP.SwitchRates.rate_le_of`), and bounds the
rate of the switch exRec with `3` attempts (`AGP.Switch.IsMalignant`: `3 · 142 + 149 = 575`
locations, `8` ancillas, `27 119` malignant pairs) by `28 300 q²` for `q ≤ 1 / 38925`, below the
rate `38 925 q²` of the aligned `CNOT` exRec (`AGP.SwitchRates.rate_cnotA_le`).

## Main statements

* `AGP.SwitchRates.rate_le_of`: the rate bound for a threshold given as `t`.
* `AGP.SwitchRates.rate_switch_le`: the rate of the switch exRec with `3` attempts.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2), §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2 (eq. (14.33)), Theorem 14.6.
-/

namespace AGP

namespace SwitchRates

open Finset OneBlock

/-- **The rate of an exRec is at most `B q²`** for `N ≥ 3` and `0 ≤ q ≤ t`, when `50 t ≤ 1`,
`50 m t < 1` and `K + C t + 125000 m t ≤ B (1 - 50 m t)`. -/
theorem rate_le_of {K Cn B t : ℝ} {m N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ t)
    (ht : 50 * t ≤ 1) (hmt : 50 * m * t < 1) (hK : 0 ≤ K) (hCn : 0 ≤ Cn)
    (hB : K + Cn * t + 125000 * m * t ≤ B * (1 - 50 * m * t)) :
    (K * q ^ 2 + Cn * q ^ 3) / (1 - 50 * q) ^ m + m * (50 * q) ^ N ≤ B * q ^ 2 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : 0 ≤ t := hq0.trans hq
  have hd0 : 0 < 1 - 50 * (m : ℝ) * t := by linarith
  have hbern : 1 - 50 * (m : ℝ) * q ≤ (1 - 50 * q) ^ m := by
    have h := one_add_mul_le_pow (a := -(50 * q)) (by linarith) m
    rw [← sub_eq_add_neg] at h
    linarith
  have hmq : 50 * (m : ℝ) * q ≤ 50 * m * t := mul_le_mul_of_nonneg_left hq (by positivity)
  have hd : 1 - 50 * (m : ℝ) * t ≤ (1 - 50 * q) ^ m := by linarith
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have hnum : K * q ^ 2 + Cn * q ^ 3 ≤ (K + Cn * t) * q ^ 2 := by
    have h : Cn * q ^ 3 ≤ Cn * t * q ^ 2 := by
      calc Cn * q ^ 3 = Cn * q * q ^ 2 := by ring
        _ ≤ Cn * t * q ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCn) hq2
    linarith
  have h1 : (K * q ^ 2 + Cn * q ^ 3) / (1 - 50 * q) ^ m ≤
      (K + Cn * t) * q ^ 2 / (1 - 50 * (m : ℝ) * t) :=
    div_le_div₀ (by positivity) hnum hd0 hd
  have h2 : (m : ℝ) * (50 * q) ^ N ≤ 125000 * m * t * q ^ 2 := by
    have hp : (50 * q) ^ N ≤ (50 * q) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) hN
    have hq3 : (50 * q) ^ 3 ≤ 125000 * t * q ^ 2 := by
      calc (50 * q) ^ 3 = 125000 * q * q ^ 2 := by ring
        _ ≤ 125000 * t * q ^ 2 := by gcongr
    calc (m : ℝ) * (50 * q) ^ N ≤ m * (125000 * t * q ^ 2) :=
          mul_le_mul_of_nonneg_left (hp.trans hq3) hm0
      _ = 125000 * m * t * q ^ 2 := by ring
  have h3 : (K + Cn * t) * q ^ 2 / (1 - 50 * (m : ℝ) * t) + 125000 * m * t * q ^ 2 ≤
      B * q ^ 2 := by
    rw [div_add' _ _ _ hd0.ne', div_le_iff₀ hd0]
    have e1 := mul_le_mul_of_nonneg_right hB hq2
    have e2 : 125000 * (m : ℝ) * t * q ^ 2 * (1 - 50 * m * t) ≤ 125000 * m * t * q ^ 2 := by
      have h0 : 0 ≤ 125000 * (m : ℝ) * t * q ^ 2 := by positivity
      nlinarith [mul_nonneg h0 (show 0 ≤ 50 * (m : ℝ) * t by positivity)]
    linarith
  linarith

variable {q : ℝ}

open scoped Classical in
/-- **The rate of the switch exRec with `3` attempts** (`575` locations, `8` ancillas: two in
each of the three leading EC gadgets and in the trailing one) is at most `28 300 q²` for
`q ≤ 1 / 38925`. -/
theorem rate_switch_le (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) :
    ((((range (142 * 3 + 149) ×ˢ range (142 * 3 + 149)).filter fun x =>
      x.1 < x.2 ∧ Switch.IsMalignant 3 {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 575 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 8 + 8 * (50 * q) ^ 3 ≤ 28300 * q ^ 2 := by
  rw [Switch.card_malignantPairs (by norm_num), choose_575_three]
  have h := rate_le_of (m := 8) (K := 27119) (Cn := 31519775) (B := 28300) le_rfl hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

end SwitchRates

end AGP
