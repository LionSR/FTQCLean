/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Bridge
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.Program.PlainComp
import FTQCLean.FT.Generic.Kit.DistSpec
/-!
# Distillation programs over the qubit alphabet for Clifford + `T` words

The program of a Clifford + `T` word, each `T` gate by the injection of a magic state distilled
by `r` rounds of the `15`-qubit code, is a circuit over the qubit alphabet with the injection.
Under noise of rate `x` at the injections it is within
`√X + X / 2`, `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)`, of the measurement distribution of the
word of `k` gates, up to the union bound of the other locations. For `105 x < 1` the error
tends to `0` with the number of rounds: these programs are distillation programs for the word
at every injection rate below `1 / 105`.

## Main definitions

* `SteaneKit.distErr`: the error left by `r` rounds of distillation.
* `SteaneKit.cliffordTSpec`: the program of a Clifford + `T` word with `r` rounds of
  distillation, as a circuit over the qubit alphabet.
* `SteaneKit.distillsWord`: **the distillation programs of a Clifford + `T` word**.

## Main statements

* `SteaneKit.sharedTol_cliffordTSpec`, `SteaneKit.fragTol_cliffordTSpec`: the program tolerates
  injection faults of rate `x` up to `distErr k x r`, with one environment shared by all locations
  or an environment per system.
* `SteaneKit.tendsto_distErr`, `SteaneKit.exists_sharedTol_cliffordTSpec`: the error tends to `0`
  for `105 x < 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3–13.5, eq. (14.59).
-/

open Finset Matrix Filter Topology

namespace HilbertMB

namespace SteaneKit

open HilbertStrip MemEC MemTower Kit FProg CSSTower MTower MInj DistillTower MagicRealize CDist

/-- **The error left by `r` rounds of distillation** of `k` magic states injected at the rate
`x`: `√X + X / 2` with `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)`. -/
noncomputable def distErr (k : ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  √(k * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r)) + k * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r) / 2

/-- **The error of distillation tends to `0` with the number of rounds** for injection rates
below `1 / 105`. -/
theorem tendsto_distErr (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1) :
    Tendsto (distErr k x) atTop (𝓝 0) := by
  have hX : Tendsto (fun r : ℕ => (105 : ℝ) ^ (2 ^ r - 1) * x ^ 2 ^ r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => (105 * x) ^ 2 ^ r) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hx).comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
    refine squeeze_zero (fun r => by positivity) (fun r => ?_) h1
    rw [mul_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le _ _
  have h2 := hX.const_mul (k : ℝ)
  rw [mul_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  have h4 := h3.add (h2.div_const 2)
  rw [zero_div, add_zero] at h4
  exact h4

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The program of a Clifford + `T` word with `r` rounds of distillation, over the qubit
alphabet** (Gottesman, Sections 13.3–13.5): the preparation of `|A⟩` on the raw magic states
and of `|0⟩` on the other qubits, the factories, the word with its `π/8` gadgets and the `Z`
measurement of the register. -/
noncomputable def cliffordTSpec (gl : List (RGate ι)) (r : ℕ) :
    KSpec (alphabet True) (ι → F2) :=
  ofQSpec (uProg gl r)

/-- **The program of a Clifford + `T` word tolerates injection faults, with one environment shared
by all its locations** (Gottesman, Sections 13.4, 13.5, eq. (14.59) and Definition 14.1): with `r`
rounds of distillation, noise of rate at most `x` at the injections and at most `q` at the other
locations gives an outcome distribution within `N q + √X + X / 2` of the measurement distribution of
the word, `N` the number of locations and `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)` for a word of `k`
gates. -/
theorem sharedTol_cliffordTSpec (gl : List (RGate ι)) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (cliffordTSpec gl r).SharedTol isInj x (distErr gl.length x r) (wordLaw gl) := by
  refine sharedTol_ofQSpec (uProg gl r) fun I _ q hq ν hν => ?_
  exact statDist_prog_depth_le_shared (ccirc gl.get) (cmag gl.get) r (plain_wordCirc gl r)
    (adaptLaw_ccirc_word gl) (card_TIdx_le gl.get) hx hq ν hν

/-- **The program of a Clifford + `T` word tolerates injection faults** (Gottesman,
Sections 13.4, 13.5 and eq. (14.59)): with `r` rounds of distillation, noise of rate at most
`x` at the injections and at most `q` at the other locations gives an outcome distribution
within `N q + √X + X / 2` of the measurement distribution of the word, `N` the number of
locations and `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)` for a word of `k` gates. -/
theorem fragTol_cliffordTSpec (gl : List (RGate ι)) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (cliffordTSpec gl r).FragTol isInj x (distErr gl.length x r) (wordLaw gl) :=
  (sharedTol_cliffordTSpec gl r hx).fragTol

/-- **Enough rounds of distillation make the error of a Clifford + `T` word small**, for every
injection rate below `1 / 105` and with one environment shared by all locations (Gottesman,
Sections 13.3–13.5 and Definition 14.1). -/
theorem exists_sharedTol_cliffordTSpec (gl : List (RGate ι)) {x : ℝ} (hx : 105 * x < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ r, (cliffordTSpec gl r).SharedTol isInj x ε (wordLaw gl) := by
  have hx' : 105 * max x 0 < 1 := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rwa [max_eq_left h]
  obtain ⟨r, hr⟩ := ((tendsto_distErr gl.length (le_max_right x 0) hx').eventually_le_const
    hε).exists
  exact ⟨r, NoisyCircuit.KindTol.mono (sharedTol_cliffordTSpec gl r (le_max_right x 0))
    (le_max_left _ _) hr⟩

/-- **The distillation programs of a Clifford + `T` word** (Gottesman, Sections 13.3–13.5):
for every injection rate `x < 1 / 105` the programs of the word with `r` rounds of
distillation by the `15`-qubit code are distillation programs for the measurement distribution
of the word. -/
noncomputable def distillsWord (gl : List (RGate ι)) {x : ℝ} (hx : 105 * x < 1) :
    Distills (alphabet True) isInj (wordLaw gl) x :=
  Distills.mono (x := max x 0)
    ⟨cliffordTSpec gl, distErr gl.length (max x 0),
      fun r => fragTol_cliffordTSpec gl r (le_max_right _ _),
      tendsto_distErr _ (le_max_right _ _) (by
        rcases le_total x 0 with h | h
        · rw [max_eq_right h]; norm_num
        · rwa [max_eq_left h])⟩
    (le_max_left _ _)

@[simp] theorem distillsWord_spec (gl : List (RGate ι)) {x : ℝ} (hx : 105 * x < 1) (r : ℕ) :
    (distillsWord gl hx).spec r = cliffordTSpec gl r :=
  rfl

end SteaneKit

end HilbertMB
