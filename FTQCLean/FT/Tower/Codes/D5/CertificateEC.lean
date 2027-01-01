/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.ECFT

/-!
# One level of the threshold theorem for `[[17, 1, 5]]` with a concrete error correction

The error-correction fragment `D5.ecFrag` (Steane error correction with verified ancillas,
Gottesman, Section 13.1) instantiates the hypotheses of `D5.levelReducesE` about error
correction: postselected fault tolerance (`D5.ec_isFTEC`), acceptance of the fault-free ancillas
(`D5.ecAcc_zero`) and at least three selected locations (`D5.three_le_card_ecSel`), with the
selected locations `D5.ecSel` (written `D5.ecSelG` as locations of the gadgets). The extended
rectangles have at most `2737` locations (`D5.exRecBound_ecFrag`, by kernel computation), so
with three attempts of every verified ancilla one level maps the rate `q` to
`92231275465 q ^ 3`, which is below `q` for `0 < q ≤ 1 / 350000`.

* `D5.levelReducesEC`: one level, with the wide checks `CSS.ChecksCoreW` of the data as the only
  hypothesis;
* `D5.levelReducesEC_three`: the same with three attempts, at the rate `92231275465 q ^ 3`;
* `D5.oneLevelRate_lt`: the one-level rate is below `q` for `0 < q ≤ 1 / 350000`.

The wide checks `CSS.ChecksCoreW (D5.data D5.ecFrag D5.ecTrack) tri17.toCSSCode` (the rectangle
signatures of the gate and error-correction fragments, ECRP-free tracking and the propagation
through every column) are a hypothesis here; they are finite statements, decided by the kernel
in `FTQCLean.FT.Tower.Codes.D5.Core` (`D5.core`), where one level holds without hypotheses on the
gadgets (`D5.levelReduces_three`).

**Scope restriction (deterministic acceptance; one level):** acceptance is a deterministic
function of the record flip of the faults, and only one level is composed. Documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Theorem 14.6; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

/-- **The size of the extended rectangles** (Gottesman, Section 10.6): the largest rectangle, of
the `CNOT`, has `17 + 2 · 680` locations, and an extended rectangle adds the `2 · 680` locations
of the two leading error corrections. -/
theorem exRecBound_ecFrag : (gadgets (data ecFrag ecTrack)).exRecBound = 2737 := by
  decide +kernel

/-- The number of sets of three locations of three attempts of every extended rectangle. -/
theorem cast_choose_exRecBound_ecFrag :
    ((((2 + 1) * (gadgets (data ecFrag ecTrack)).exRecBound).choose 3 : ℕ) : ℝ) =
      92231275465 := by
  rw [exRecBound_ecFrag, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

/-- The selected locations `D5.ecSel`, as locations of the error-correction fragment of the
gadgets (Gottesman, Section 13.1 and Section 14.5.2). -/
abbrev ecSelG : (gadgets (data ecFrag ecTrack)).ec.Loc → Prop := ecSel

/-- Whether a location of the error-correction fragment of the gadgets is selected is decidable. -/
instance : DecidablePred ecSelG := fun l => inferInstanceAs (Decidable (isPrepLoc l = true))

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **One level of the threshold theorem for `[[17, 1, 5]]` with Steane error correction by
verified ancillas** (Gottesman, Theorem 14.6 with Section 13.1 and Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9): with `m + 1 ≥ 3` attempts of
every verified ancilla, adversarial noise of rate `q` on the compiled circuit with
repeat-until-success ancillas is simulated by adversarial noise of rate
`C((m + 1) exRecBound, 3) q ^ 3` on `C`.

The wide checks `core` are a hypothesis, instantiated by `D5.core`.

**Scope restriction (deterministic acceptance; one level):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReducesEC (core : ChecksCoreW (data ecFrag ecTrack) tri17.toCSSCode)
    (C : Circ Out) {m : ℕ} (hm : 2 ≤ m) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((gadgets (data ecFrag ecTrack)).selModelE C m ecSelG (acc ecFrag ecTrack)
      ecAcc) (pauliModel C) q
      (((m + 1) * (gadgets (data ecFrag ecTrack)).exRecBound).choose 3 * q ^ 3) :=
  levelReducesE ecFrag ecTrack ecSelG ecAcc core ecAcc_zero ec_isFTEC three_le_card_ecSel C hm
    hC hq

/-- **One level with three attempts** (Gottesman, Theorem 14.6; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9): with three attempts of every verified ancilla, noise of rate `q` is
simulated by noise of rate `92231275465 q ^ 3 = C(3 · 2737, 3) q ^ 3`.

**Scope restriction (deterministic acceptance; one level):** see `D5.levelReducesEC`. -/
theorem levelReducesEC_three (core : ChecksCoreW (data ecFrag ecTrack) tri17.toCSSCode)
    (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((gadgets (data ecFrag ecTrack)).selModelE C 2 ecSelG (acc ecFrag ecTrack)
      ecAcc) (pauliModel C) q (92231275465 * q ^ 3) := by
  have h := levelReducesEC (I := I) core C le_rfl hC hq
  rwa [cast_choose_exRecBound_ecFrag] at h

/-- **The pseudo-threshold of one level** (Gottesman, Section 14.5.2): for `0 < q ≤ 1 / 350000`
the one-level rate `92231275465 q ^ 3` is below `q`. -/
theorem oneLevelRate_lt {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 350000) :
    92231275465 * q ^ 3 < q := by
  have h2 : q ^ 2 ≤ (1 / 350000) ^ 2 := pow_le_pow_left₀ hq.le hq' 2
  have h : 92231275465 * q ^ 2 < 1 := by nlinarith
  nlinarith

end FTQCLean.Tower.D5
