/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.D5.SelLevelTower
import FTQCLean.FT.GenericThreshold

/-!
# The threshold theorem for the `[[17, 1, 5]]` tower

The tower of a well-formed circuit `C` for the `[[17, 1, 5]]` code with Steane error correction
by verified ancillas, three attempts of every verified ancilla at every level of encoding, is
the family of models `Gadgets.selLevel … k C`: the level `k` model is `C` encoded `k` times with
the attempts of every level (Gottesman, Section 14.5.2). Every level reduces the rate `q` to
`c q ^ 3`, `c = C(24633, 3) = 2490851156556`, uniformly in the level
(`D5.levelReduces_selLevel_succ_uniform`). The threshold is `q₀ = c ^ (-1 / 2)`, which exceeds
`1 / 1580000` (`D5.one_div_lt_thresholdRate_sel`). Below it, the level `l` under adversarial
local stochastic noise of rates at most `p` is within `|C| p (c p ^ 2) ^ ((3 ^ l - 1) / 2)` of
the ideal output distribution of `C` (`D5.tvDist_selLevel_le`), and the tower tolerates every
rate `p ≤ 1 / 1580000` (`D5.toleratesRate_selLevel`). No hypothesis beyond well-formedness of
`C` is made.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4,
Theorem 14.7, eqs. (14.50) and (14.55)–(14.57), Section 13.1 and Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

**Scope restriction (selection at every level; deterministic acceptance):** the noisy circuits
of the tower are the models with repeat-until-success ancillas of `Gadgets.selLevel`, whose
verified ancillas are accepted by the record rules of `D5.selRules`; see
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.D5.one_div_lt_thresholdRate_sel`: `1 / 1580000 < 2490851156556 ^ (-1 / 2)`.
* `FTQCLean.Tower.D5.tvDist_selLevel_le`, `FTQCLean.Tower.D5.tvDist_selLevel_le_thresholdRate`:
  the accuracy of the level `l`.
* `FTQCLean.Tower.D5.toleratesRate_selLevel`: the rates `p ≤ 1 / 1580000` are tolerated.
-/

open Finset

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- **The normalized rate below the threshold**: `2490851156556 q ^ 2 < 1` for
`0 ≤ q ≤ 1 / 1580000`. -/
theorem selNormRate_lt_one {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 1580000) :
    2490851156556 * q ^ 2 < 1 := by
  have h2 : q ^ 2 ≤ (1 / 1580000) ^ 2 := pow_le_pow_left₀ hq hq' 2
  nlinarith

/-- **The threshold of the `[[17, 1, 5]]` tower** (Gottesman, eq. (14.50)): `1 / 1580000` is below
`q₀ = 2490851156556 ^ (-1 / 2)`. -/
theorem one_div_lt_thresholdRate_sel : (1 / 1580000 : ℝ) < thresholdRate 2490851156556 2 :=
  (lt_thresholdRate_iff (by norm_num) two_ne_zero (by norm_num)).2
    (selNormRate_lt_one (by norm_num) le_rfl)

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The accuracy of the level `l` of the `[[17, 1, 5]]` tower** (Gottesman, Theorem 10.4 and
eqs. (14.55)–(14.57), `t = 2`): for a well-formed circuit `C` and `0 ≤ p ≤ 1 / 1580000`, the
level `l` under adversarial local stochastic noise of rates at most `p` is within
`|C| p (2490851156556 p ^ 2) ^ (∑_{j < l} 3 ^ j)` of the ideal output distribution of `C`,
`|C|` the number of locations of `C`.

**Scope restriction (selection at every level; deterministic acceptance):** see the module
docstring. -/
theorem tvDist_selLevel_le (C : Circ Out) (hC : C.frag.WellFormed) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 1580000) (l : ℕ)
    (ν : AdvNoise (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 l C) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (C.out 0) ≤
      Fintype.card C.frag.Loc * (p * (2490851156556 * p ^ 2) ^ ∑ j ∈ range l, 3 ^ j) := by
  have h := totalVariationDistance_out_ideal_le_of_levelReduces
    (fun k => Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C) (t := 2)
    (by norm_num) hp0 (selNormRate_lt_one hp0 hp).le
    (fun k q hq _ => levelReduces_selLevel_succ_uniform k C hC hq) l ν hν
  rw [Fintype.card_congr (Gadgets.selLevelZeroEquiv selRules 2 C)] at h
  exact h

/-- **The accuracy of the level `l` in terms of the threshold** (Gottesman, Theorem 14.7 and
eq. (14.57), `t = 2`): under the hypotheses of `D5.tvDist_selLevel_le`, the level `l` is within
`|C| q₀ (p / q₀) ^ (3 ^ l)` of the ideal output distribution of `C`,
`q₀ = 2490851156556 ^ (-1 / 2)`.

**Scope restriction (selection at every level; deterministic acceptance):** see the module
docstring. -/
theorem tvDist_selLevel_le_thresholdRate (C : Circ Out) (hC : C.frag.WellFormed) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 1580000) (l : ℕ)
    (ν : AdvNoise (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 l C) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (C.out 0) ≤ Fintype.card C.frag.Loc *
      (thresholdRate 2490851156556 2 * (p / thresholdRate 2490851156556 2) ^ (3 ^ l)) := by
  have h := tvDist_le_thresholdRate_pow
    (fun k => Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C) (t := 2)
    (by norm_num) two_ne_zero hp0 (hp.trans one_div_lt_thresholdRate_sel.le)
    (fun k q hq _ => levelReduces_selLevel_succ_uniform k C hC hq) l ν hν
  rw [Fintype.card_congr (Gadgets.selLevelZeroEquiv selRules 2 C)] at h
  exact h

/-- **The threshold theorem for the `[[17, 1, 5]]` tower** (Gottesman, Theorem 10.4 and
Theorem 14.7, `t = 2`; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): for every
well-formed circuit, the tower with three attempts of every verified ancilla at every level
tolerates every rate `0 ≤ p ≤ 1 / 1580000`.

**Scope restriction (selection at every level; deterministic acceptance):** see the module
docstring. -/
theorem toleratesRate_selLevel (C : Circ Out) (hC : C.frag.WellFormed) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 1580000) :
    ToleratesRate I (fun k => Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C)
      p :=
  _root_.toleratesRate_of_levelReduces
    (fun k => Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C) (t := 2)
    (by norm_num) hp0 (selNormRate_lt_one hp0 hp)
    (fun k q hq _ => levelReduces_selLevel_succ_uniform k C hC hq)

end FTQCLean.Tower.D5
