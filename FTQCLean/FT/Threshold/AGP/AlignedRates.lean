/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchRates
import FTQCLean.FT.Threshold.AGP.CNOTAlignedReduction
import FTQCLean.FT.Threshold.AGP.CSSExRecLayout

/-!
# The rates of the exRecs of `FT(C)`

The exRecs of the simulation `FT(C)` (`AGP.Compile.exSpec`) are the rest, measurement and
preparation exRecs with switch locations and the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`).
Their level reductions turn noise of rate `q` into noise of rate
`(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on the simulated location (Gottesman,
eq. (14.33)), with `n` locations, `K` malignant pairs and `m` verified ancillas. This file bounds
all of them at once by `50 720 q²` for `q ≤ 1 / 50720` and `N ≥ 3`
(`AGP.SwitchRates.rate_exSpec_le`); then `50 720 q² ≤ q` (`AGP.SwitchRates.sq_le_self_aligned`).

**The aligned `CNOT` exRec sets the threshold**: with `49 477` malignant pairs it alone needs
`q ≤ 1 / 50720` (`AGP.SwitchRates.rate_cnotA_le`); the rest, measurement and preparation exRecs
have rates at most `14 900 q²`, `600 q²` and `4 300 q²` already for `q ≤ 1 / 47010`. The threshold
of `FT(C)` is therefore `1 / 50720 ≈ 1.97 · 10⁻⁵`.

**Scope restriction (switch location):** these are the exRecs of AGP's gadgets with a switch
location after every verification, not AGP's circuit, and the bounds are the rate expressions of
one level.

## Main definitions

* `AGP.SwitchRates.nAnc`: the number of verified ancillas of the exRec of a location.

## Main statements

* `AGP.SwitchRates.rate_exSpec_le`: the rate of every exRec of `FT(C)` is at most `50 720 q²`.
* `AGP.SwitchRates.sq_le_self_aligned`: `50 720 q² ≤ q` below the threshold.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2), §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2 (eq. (14.33)), Theorem 14.6.
-/

namespace AGP

namespace SwitchRates

open Finset OneBlock

variable {Q : Type}

/-- The number of verified ancillas of the exRec of a location: two in each EC gadget, and the
verified ancilla of a preparation gadget. -/
def nAnc : CSSTower.Op Q → ℕ
  | .prep _ => 3
  | .cnot _ _ _ => 8
  | .meas _ => 2
  | .wait _ => 4

open scoped Classical in
/-- **The rates of the exRecs of `FT(C)`**: for `N ≥ 3` and `q ≤ 1 / 50720`, the rate of the exRec
of every location is at most `50 720 q²`. The aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`)
sets the bound `1 / 50720`. -/
theorem rate_exSpec_le (b : Bool) (op : CSSTower.Op Q) {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 50720) :
    ((((range (Compile.exSpec b op).n ×ˢ range (Compile.exSpec b op).n).filter fun x =>
      x.1 < x.2 ∧ (Compile.exSpec b op).IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose (Compile.exSpec b op).n 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ nAnc op +
      nAnc op * (50 * q) ^ N ≤ 50720 * q ^ 2 := by
  have hq' : q ≤ 1 / 47010 := hq.trans (by norm_num)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  cases op with
  | prep _ =>
    cases b
    · have h := rate_prepS0_le hN hq0 hq'
      simp only [Compile.exSpec, n_prepSSpec, nAnc, Nat.cast_ofNat]
      linarith
    · have h := rate_prepSP_le hN hq0 hq'
      simp only [Compile.exSpec, n_prepSSpec, nAnc, Nat.cast_ofNat]
      linarith
  | cnot _ _ _ =>
    have h := rate_cnotA_le hN hq0 hq
    simpa only [Compile.exSpec, n_cnotASpec, nAnc, Nat.cast_ofNat] using h
  | meas _ =>
    cases b
    · have h := rate_measSZ_le hN hq0 hq'
      simp only [Compile.exSpec, n_measSSpec, nAnc, Nat.cast_ofNat]
      linarith
    · have h := rate_measSX_le hN hq0 hq'
      simp only [Compile.exSpec, n_measSSpec, nAnc, Nat.cast_ofNat]
      linarith
  | wait _ =>
    have h := rate_restS_le hN hq0 hq'
    simp only [Compile.exSpec, n_restSSpec.1, nAnc, Nat.cast_ofNat]
    linarith

/-- **The level map below the threshold of `FT(C)`**: `50 720 q² ≤ q` for `0 ≤ q ≤ 1 / 50720`. -/
theorem sq_le_self_aligned {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720) : 50720 * q ^ 2 ≤ q := by
  have h : 50720 * q ≤ 1 := by linarith
  nlinarith

end SwitchRates

end AGP
