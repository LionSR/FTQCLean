/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.OneBlockReduction
import FTQCLean.FT.Threshold.AGP.SwitchCount
import FTQCLean.FT.Threshold.AGP.SwitchMeasZCert
import FTQCLean.FT.Threshold.AGP.SwitchMeasXCert
import FTQCLean.FT.Threshold.AGP.SwitchPrep0Cert
import FTQCLean.FT.Threshold.AGP.SwitchPrepPCert

/-!
# The rates of the exRecs of AGP's gadgets with a switch location

The level reduction of an exRec with `n` locations, `K` malignant pairs and `m` verified ancillas
of at most `50` locations each, with `N` attempts per ancilla, turns noise of rate `q` into noise of
rate `(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on the simulated location (Gottesman,
eq. (14.33); `AGP.OneBlock.Cert.levelReduces`, `PSDag.PSFT.levelReduces_attempts`). This file
bounds this rate for every exRec of AGP's gadgets with a switch location, with the counts of
malignant pairs certified in the modules before it, for `q ≤ 1 / 47010` and `N ≥ 3` (`N = 3` for
the switch exRec):

| exRec | locations | ancillas | malignant pairs | rate at most |
|---|---|---|---|---|
| `CNOT` | `631` | `8` | `45 701` | `47 010 q²` |
| switch (`N = 3`) | `631` | `8` | `35 089` | `36 400 q²` |
| rest | `319` | `4` | `14 617` | `14 900 q²` |
| `Z`-measurement | `163` | `2` | `409` | `450 q²` |
| `X`-measurement | `163` | `2` | `577` | `600 q²` |
| `|0̄⟩`-preparation | `220` | `3` | `4 152` | `4 300 q²` |
| `|+̄⟩`-preparation | `220` | `3` | `3 648` | `3 800 q²` |

The `CNOT` row is proved with the `CNOT` exRec whose two leading EC gadgets couple their
ancillas in opposite orders, in `AGP/CNOTSwitchReduction` (`AGP.SwitchRates.rate_cnotS_le`);
among the exRecs of this table it dominates, and `47 010 q² ≤ q` for `q ≤ 1 / 47010`. The
simulation `FT(C)` uses instead the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`, every EC gadget
in the same order), with `49 477` malignant pairs: its rate is at most `50 720 q²` for
`q ≤ 1 / 50720`, so it sets the threshold of `FT(C)` at `1 / 50720 ≈ 1.97 · 10⁻⁵`
(`AGP.SwitchRates.rate_exSpec_le`). This is below the value `1 / 36600 ≈ 2.73 · 10⁻⁵` of AGP's
circuit (`AGP.OneBlock.rate_le`, `AGP.levelReduces_three`). The cause is the switch locations
inside every EC gadget, which raise the count of the `CNOT` exRec from `35 235` to `45 701`
(`49 477` aligned); the switch exRec itself, with its extra EC gadget, stays below the `CNOT`
exRec for `N = 3` (for `N = 4` it would dominate).

**Scope restriction (switch location):** these are the exRecs of AGP's gadgets with a switch
location after every verification, not AGP's circuit, and the bounds are the rate expressions of
one level; the numbers of ancillas are those of the gadgets (two per EC gadget).

## Main statements

* `AGP.SwitchRates.rate_le_of`: the rate bound for a threshold `1 / T` given as `t`.
* `AGP.SwitchRates.rate_switch_le`,
  `AGP.SwitchRates.rate_restS_le`, `AGP.SwitchRates.rate_measSZ_le`,
  `AGP.SwitchRates.rate_measSX_le`, `AGP.SwitchRates.rate_prepS0_le`,
  `AGP.SwitchRates.rate_prepSP_le`: the rates of the exRecs.
* `AGP.SwitchRates.sq_le_self`: `47 010 q² ≤ q` below the threshold.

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

/-- `C(631, 3) = 41 674 395`. -/
theorem choose_631_three : Nat.choose 631 3 = 41674395 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `C(319, 3) = 5 359 519`. -/
theorem choose_319_three : Nat.choose 319 3 = 5359519 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `C(163, 3) = 708 561`. -/
theorem choose_163_three : Nat.choose 163 3 = 708561 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `C(220, 3) = 1 750 540`. -/
theorem choose_220_three : Nat.choose 220 3 = 1750540 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

variable {q : ℝ}

open scoped Classical in
/-- **The rate of the switch exRec with `3` attempts** (`631` locations, `8` ancillas: two in
each of the three leading EC gadgets and in the trailing one) is at most `36 400 q²` for
`q ≤ 1 / 47010`. -/
theorem rate_switch_le (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range (156 * 3 + 163) ×ˢ range (156 * 3 + 163)).filter fun x =>
      x.1 < x.2 ∧ Switch.IsMalignant 3 {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 631 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 8 + 8 * (50 * q) ^ 3 ≤ 36400 * q ^ 2 := by
  rw [Switch.card_malignantPairs (by norm_num), choose_631_three]
  have h := rate_le_of (m := 8) (K := 35089) (Cn := 41674395) (B := 36400) le_rfl hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the rest exRec with switch locations** (`319` locations, `4` ancillas) is at
most `14 900 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_restS_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 319 ×ˢ range 319).filter fun x =>
      x.1 < x.2 ∧ restSSpec.IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 319 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 4 + 4 * (50 * q) ^ N ≤ 14900 * q ^ 2 := by
  rw [card_restS, choose_319_three]
  have h := rate_le_of (m := 4) (K := 14617) (Cn := 5359519) (B := 14900) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the `Z`-measurement exRec with switch locations** (`163` locations, `2`
ancillas) is at most `450 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_measSZ_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 163 ×ˢ range 163).filter fun x =>
      x.1 < x.2 ∧ (measSSpec false).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 163 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 2 + 2 * (50 * q) ^ N ≤ 450 * q ^ 2 := by
  rw [card_measSZ, choose_163_three]
  have h := rate_le_of (m := 2) (K := 409) (Cn := 708561) (B := 450) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the `X`-measurement exRec with switch locations** (`163` locations, `2`
ancillas) is at most `600 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_measSX_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 163 ×ˢ range 163).filter fun x =>
      x.1 < x.2 ∧ (measSSpec true).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 163 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 2 + 2 * (50 * q) ^ N ≤ 600 * q ^ 2 := by
  rw [card_measSX, choose_163_three]
  have h := rate_le_of (m := 2) (K := 577) (Cn := 708561) (B := 600) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the `|0̄⟩`-preparation exRec with switch locations** (`220` locations, `3`
ancillas) is at most `4 300 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_prepS0_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 220 ×ˢ range 220).filter fun x =>
      x.1 < x.2 ∧ (prepSSpec false).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 220 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 3 + 3 * (50 * q) ^ N ≤ 4300 * q ^ 2 := by
  rw [card_prepS0, choose_220_three]
  have h := rate_le_of (m := 3) (K := 4152) (Cn := 1750540) (B := 4300) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the `|+̄⟩`-preparation exRec with switch locations** (`220` locations, `3`
ancillas) is at most `3 800 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_prepSP_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 220 ×ˢ range 220).filter fun x =>
      x.1 < x.2 ∧ (prepSSpec true).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 220 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 3 + 3 * (50 * q) ^ N ≤ 3800 * q ^ 2 := by
  rw [card_prepSP, choose_220_three]
  have h := rate_le_of (m := 3) (K := 3648) (Cn := 1750540) (B := 3800) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

/-- **Below the threshold `1 / 47010` the level map decreases the rate**: `47 010 q² ≤ q`. -/
theorem sq_le_self (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) : 47010 * q ^ 2 ≤ q := by
  have h : 47010 * q ≤ 1 := by linarith
  nlinarith

end SwitchRates

end AGP
