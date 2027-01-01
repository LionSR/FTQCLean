/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.CNOTAlignedReduction
import FTQCLean.FT.Threshold.AGP.ExRec.Layout

/-!
# The rates of the exRecs of `FT(C)`

The exRecs of the simulation `FT(C)` (`AGP.Compile.exSpec`) are AGP's rest, measurement and
preparation exRecs and the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`). Their level reductions
turn noise of rate `q` into noise of rate `(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on the
simulated location (Gottesman, eq. (14.33)), with `n` locations, `K` malignant pairs and `m`
verified ancillas:

| exRec | locations | ancillas | malignant pairs | rate at most |
|---|---|---|---|---|
| aligned `CNOT` | `575` | `8` | `37 689` | `38 925 q²` |
| rest | `291` | `4` | `11 219` | `11 500 q²` |
| `Z`-measurement | `149` | `2` | `367` | `600 q²` |
| `X`-measurement | `149` | `2` | `493` | `600 q²` |
| `|0̄⟩`-preparation | `199` | `3` | `2 620` | `2 700 q²` |
| `|+̄⟩`-preparation | `199` | `3` | `2 368` | `2 700 q²` |

This file bounds all of them at once by `38 925 q²` for `q ≤ 1 / 38925` and `N ≥ 3`
(`AGP.SwitchRates.rate_exSpec_le`); then `38 925 q² ≤ q` (`AGP.SwitchRates.sq_le_self_aligned`).

**The aligned `CNOT` exRec sets the threshold** `1 / 38925 ≈ 2.57 · 10⁻⁵` of `FT(C)`. AGP's
value `2.73 · 10⁻⁵` (§8.3, Theorem 3) comes from the `35 235` malignant pairs of their `CNOT`
exRec, whose target block runs its EC gadgets in the mirrored order (Fig. 11). A threshold of the
whole simulation needs the largest count over the exRecs that occur (AGP Theorem 2), and the EC
gadget on a block between two `CNOT` gates is the trailing gadget of one exRec and the leading
gadget of the next. In the circuit `CNOT(a, b) CNOT(b, c) CNOT(c, a)` the mirrored configuration
asks the input blocks of each gate for opposite orders, which an odd cycle forbids, so some `CNOT`
exRec of that circuit has another configuration, with at least `36 651` malignant pairs. With one
order everywhere every exRec is the aligned one, with `37 689`.

## Main definitions

* `AGP.SwitchRates.nAnc`: the number of verified ancillas of the exRec of a location.

## Main statements

* `AGP.SwitchRates.rate_exSpec_le`: the rate of every exRec of `FT(C)` is at most `38 925 q²`.
* `AGP.SwitchRates.sq_le_self_aligned`: `38 925 q² ≤ q` below the threshold.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2), §8.3
(Theorem 3), Fig. 11; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft
of 31 March 2026), Section 14.5.2 (eq. (14.33)), Theorem 14.6.
-/

namespace AGP

namespace SwitchRates

open Finset OneBlock

variable {Q : Type} {q : ℝ}

open scoped Classical in
/-- **The rate of the rest exRec** (`291` locations, `4` ancillas) is at most `11 500 q²` for
`N ≥ 3` and `q ≤ 1 / 36600`. -/
theorem rate_rest_le {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    ((((range 291 ×ˢ range 291).filter fun x =>
      x.1 < x.2 ∧ restSpec.IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 291 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 4 + 4 * (50 * q) ^ N ≤ 11500 * q ^ 2 := by
  rw [card_rest, choose_291_three]
  have h := rate_le (m := 4) (K := 11219) (Cn := 4064785) (B := 11500) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

open scoped Classical in
/-- **The rate of the measurement exRecs** (`149` locations, `2` ancillas) is at most `600 q²` for
`N ≥ 3` and `q ≤ 1 / 36600`. -/
theorem rate_meas_le (x : Bool) {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    ((((range 149 ×ˢ range 149).filter fun y =>
      y.1 < y.2 ∧ (measSpec x).IsMalignant {y.1, y.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 149 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 2 + 2 * (50 * q) ^ N ≤ 600 * q ^ 2 := by
  cases x
  · rw [card_measZ, choose_149_three]
    have h := rate_le (m := 2) (K := 367) (Cn := 540274) (B := 600) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h
  · rw [card_measX, choose_149_three]
    have h := rate_le (m := 2) (K := 493) (Cn := 540274) (B := 600) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h

open scoped Classical in
/-- **The rate of the preparation exRecs** (`199` locations, `3` ancillas) is at most `2 700 q²`
for `N ≥ 3` and `q ≤ 1 / 36600`. -/
theorem rate_prep_le (plus : Bool) {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    ((((range 199 ×ˢ range 199).filter fun x =>
      x.1 < x.2 ∧ (prepSpec plus).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 199 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 3 + 3 * (50 * q) ^ N ≤ 2700 * q ^ 2 := by
  cases plus
  · rw [card_prep0, choose_199_three]
    have h := rate_le (m := 3) (K := 2620) (Cn := 1293699) (B := 2700) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h
  · rw [card_prepP, choose_199_three]
    have h := rate_le (m := 3) (K := 2368) (Cn := 1293699) (B := 2700) hN hq0 hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h ⊢
    exact h

/-- The number of verified ancillas of the exRec of a location: two in each EC gadget, and the
verified ancilla of a preparation gadget. -/
def nAnc : CSSTower.Op Q → ℕ
  | .prep _ => 3
  | .cnot _ _ _ => 8
  | .meas _ => 2
  | .wait _ => 4

open scoped Classical in
/-- **The rates of the exRecs of `FT(C)`**: for `N ≥ 3` and `q ≤ 1 / 38925`, the rate of the exRec
of every location is at most `38 925 q²`. The aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`)
sets the bound `1 / 38925`. -/
theorem rate_exSpec_le (b : Bool) (op : CSSTower.Op Q) {N : ℕ} (hN : 3 ≤ N) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 38925) :
    ((((range (Compile.exSpec b op).n ×ˢ range (Compile.exSpec b op).n).filter fun x =>
      x.1 < x.2 ∧ (Compile.exSpec b op).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose (Compile.exSpec b op).n 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ nAnc op +
      nAnc op * (50 * q) ^ N ≤ 38925 * q ^ 2 := by
  have hq' : q ≤ 1 / 36600 := hq.trans (by norm_num)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  cases op with
  | prep _ =>
    have h := rate_prep_le b hN hq0 hq'
    simp only [Compile.exSpec, n_prepSpec, nAnc, Nat.cast_ofNat]
    linarith
  | cnot _ _ _ =>
    have h := rate_cnotA_le hN hq0 hq
    simpa only [Compile.exSpec, n_cnotASpec, nAnc, Nat.cast_ofNat] using h
  | meas _ =>
    have h := rate_meas_le b hN hq0 hq'
    simp only [Compile.exSpec, n_measSpec, nAnc, Nat.cast_ofNat]
    linarith
  | wait _ =>
    have h := rate_rest_le hN hq0 hq'
    simp only [Compile.exSpec, n_restSpec, nAnc, Nat.cast_ofNat]
    linarith

/-- **The level map below the threshold of `FT(C)`**: `38 925 q² ≤ q` for `0 ≤ q ≤ 1 / 38925`. -/
theorem sq_le_self_aligned (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) : 38925 * q ^ 2 ≤ q := by
  have h : 38925 * q ≤ 1 := by linarith
  nlinarith

end SwitchRates

end AGP
