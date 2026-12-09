/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.D5.CertificateEC
import FTQCLean.FT.Tower.Post.SelTower
import FTQCLean.FT.GenericThreshold

/-!
# The rate recursion of the `[[17, 1, 5]]` tower

One level of the `[[17, 1, 5]]` code with Steane error correction by verified ancillas and three
attempts of every verified ancilla maps the rate `q` to `c q ^ 3`, `c = 92231275465 = C(8211, 3)`
(`D5.levelReduces_three`). For a tower of noisy circuits whose consecutive levels reduce at this
rate, the threshold is `q₀ = c ^ (-1 / 2) = 1 / √c`, which exceeds `1 / 350000`, and the level `l`
is within `|C₀| q₀ (p / q₀) ^ (3 ^ l)` of the ideal output distribution.

**Scope restriction (selection at every level):** the theorems take the one-level reductions of
the tower as the hypothesis `hred`. It is proved only from a model with selection at the
outermost level of encoding to an ordinary circuit (`D5.levelReduces_three`, target
`pauliModel C`); the models with selection at every level and their one-level reductions are not
constructed (design and obstruction in `FTQCLean.FT.Tower.Post.SelTower`). Documented in
`docs/paper-gaps/agp_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.7,
eqs. (14.50) and (14.55)–(14.57), Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9.

## Main statements

* `FTQCLean.Tower.D5.one_div_lt_thresholdRate`: `1 / 350000 < 92231275465 ^ (-1 / 2)`.
* `FTQCLean.Tower.D5.tvDist_le_of_levelReduces`: the accuracy of the level `l`.
* `FTQCLean.Tower.D5.toleratesRate_of_levelReduces`: the rates `p ≤ 1 / 350000` are tolerated.
-/

namespace FTQCLean.Tower.D5

/-- **The normalized rate below the pseudo-threshold**: `92231275465 q ^ 2 < 1` for
`0 < q ≤ 1 / 350000`. -/
theorem normRate_lt_one {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 350000) :
    92231275465 * q ^ 2 < 1 := by
  have h := oneLevelRate_lt hq hq'
  rw [show (92231275465 : ℝ) * q ^ 3 = 92231275465 * q ^ 2 * q by ring] at h
  exact (mul_lt_iff_lt_one_left hq).1 h

/-- **The threshold of the `[[17, 1, 5]]` rate recursion** (Gottesman, eq. (14.50)): `1 / 350000`
is below `q₀ = 92231275465 ^ (-1 / 2)`. -/
theorem one_div_lt_thresholdRate : (1 / 350000 : ℝ) < thresholdRate 92231275465 2 :=
  (lt_thresholdRate_iff (by norm_num) two_ne_zero (by norm_num)).2
    (normRate_lt_one (by norm_num) le_rfl)

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **The accuracy of the level `l` of a `[[17, 1, 5]]` tower** (Gottesman, Theorem 14.7 and
eq. (14.57), `t = 2`): if every level of the tower reduces the rate `q ≤ p` to
`92231275465 q ^ 3` and `0 ≤ p ≤ 1 / 350000`, then the level `l` under noise of rates at most `p`
is within `|C₀| q₀ (p / q₀) ^ (3 ^ l)` of the ideal output distribution, `q₀ = 1 / √92231275465`.

**Scope restriction (selection at every level):** see the module docstring and
`docs/paper-gaps/agp_postselected_preparation.tex`. -/
theorem tvDist_le_of_levelReduces [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 350000)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (92231275465 * q ^ 3))
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ Fintype.card (Loc 0) *
      (thresholdRate 92231275465 2 * (p / thresholdRate 92231275465 2) ^ (3 ^ l)) :=
  tvDist_le_thresholdRate_pow N (by norm_num) two_ne_zero hp0
    (hp.trans one_div_lt_thresholdRate.le) hred l ν hν

/-- **The threshold theorem for a `[[17, 1, 5]]` tower** (Gottesman, Theorem 10.4 and
Theorem 14.7, `t = 2`): if every level of the tower reduces the rate `q ≤ p` to
`92231275465 q ^ 3`, the tower tolerates every rate `0 ≤ p ≤ 1 / 350000`.

**Scope restriction (selection at every level):** see the module docstring and
`docs/paper-gaps/agp_postselected_preparation.tex`. -/
theorem toleratesRate_of_levelReduces [Finite (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 350000)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (92231275465 * q ^ 3)) :
    ToleratesRate I N p := by
  refine _root_.toleratesRate_of_levelReduces N (by norm_num) hp0 ?_ hred
  rcases hp0.eq_or_lt with rfl | hp0'
  · norm_num
  · exact normRate_lt_one hp0' hp

end FTQCLean.Tower.D5
