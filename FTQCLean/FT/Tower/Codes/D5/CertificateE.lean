/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.Certificate
import FTQCLean.FT.Tower.Post.SelectEC

/-!
# The `[[17, 1, 5]]` certificate with postselected error correction

Steane error correction with verified ancillas (Gottesman, Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7) prepares its ancillas inside the
error-correction fragment and rejects them on a nontrivial verification. A fragment that does
not branch cannot satisfy ECRP and ECCP on its rejected branches: one fault in a rejected ancilla
may leave an error of high weight. This file therefore replaces the hypothesis of fault
tolerance of error correction in `D5.certificateP` by its postselected form (ECRP and ECCP on
the branches whose verified ancillas, at the locations `ecSel`, are accepted by `ecAcc`), and
uses the selection model `Gadgets.selModelE`, which repeats the verified ancillas of error
correction as well as the verified preparations.

* `D5.checksPWE`: the checks of a postselected certificate with postselected error correction
  for `2` errors, from the wide checks `CSS.ChecksCoreW` of the data and postselected fault
  tolerance of its error correction.
* `D5.certificatePE`: the certificate.
* `D5.levelReducesE`: one level of the threshold theorem for `[[17, 1, 5]]` with
  repeat-until-success ancillas in preparations and error correction, at rate
  `C((m + 1) exRecBound, 3) q ^ 3`.

**Scope restriction (error correction and wide checks not instantiated):** the wide checks
`CSS.ChecksCoreW (D5.data ec ecTrack) tri17.toCSSCode` and postselected fault tolerance of the
error-correction fragment are hypotheses; no error-correction fragment with verified ancillas is
written down here. Documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Theorem 14.6, Definitions 10.13–10.18; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

variable {E : Type} [Fintype E] [DecidableEq E]
variable (ec : Frag (Fin 17 ⊕ E)) (ecTrack : Symp (Fin 17) F2 → (ec.Loc → F2) → Symp (Fin 17) F2)
variable (ecSel : (gadgets (data ec ecTrack)).ec.Loc → Prop)
  (ecAcc : ({e // ecSel e} → Symp ((gadgets (data ec ecTrack)).B ⊕
    (gadgets (data ec ecTrack)).EAnc) F2) → Bool)

/-- **The checks of the postselected certificate of `[[17, 1, 5]]` for `2` errors with
postselected error correction** (Gottesman, Section 13.1 with Definitions 10.13–10.18): the
postselected preparation conditions, the distance `5` and the decoder are proved; the wide
checks of the data and postselected fault tolerance of its error correction are the hypotheses.

**Scope restriction (error correction and wide checks not instantiated):** see the module
docstring and `docs/paper-gaps/agp05_postselected_preparation.tex`. -/
def checksPWE (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode) (hacc0 : ecAcc 0 = true)
    (hec : ((gadgets (data ec ecTrack)).ecGadget.restrict
      fun φ => ecAcc fun a => φ.val a.val).IsFTEC tri17.toCSSCode.toStabCode.hat 2) :
    ChecksPWE (data ec ecTrack) tri17.toCSSCode 2 where
  toChecksCoreW := core
  dist := distGE_five
  decZ_dual := dec_dual
  decX_dual := dec_dual
  ecSel := ecSel
  ecAcc := ecAcc
  ecAcc_zero := hacc0
  ec := hec
  acc := acc ec ecTrack
  acc_zero := acc_zero ec ecTrack
  prepZero_faultSetsPost := prepZero_faultSetsPost ec ecTrack
  prepPlus_faultSetsPost := prepPlus_faultSetsPost ec ecTrack

/-- **The postselected certificate of `[[17, 1, 5]]` for `2` errors with postselected error
correction** (Gottesman, Section 13.1 and Section 14.5.2).

**Scope restriction (error correction and wide checks not instantiated):** see the module
docstring and `docs/paper-gaps/agp05_postselected_preparation.tex`. -/
noncomputable def certificatePE (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode)
    (hacc0 : ecAcc 0 = true)
    (hec : ((gadgets (data ec ecTrack)).ecGadget.restrict
      fun φ => ecAcc fun a => φ.val a.val).IsFTEC tri17.toCSSCode.toStabCode.hat 2) :
    (gadgets (data ec ecTrack)).CertificatePE 2 :=
  certificatePWE tri17.isSelfDual (checksPWE ec ecTrack ecSel ecAcc core hacc0 hec)

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **One level of the threshold theorem for `[[17, 1, 5]]` with repeat-until-success ancillas
in preparations and error correction** (Gottesman, Theorem 14.6 with Section 13.1 and
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9): with
`m + 1 ≥ 3` attempts of every verified ancilla and at least `3` selected locations in error
correction, adversarial noise of rate `q` on the compiled circuit with repeat-until-success
ancillas is simulated by adversarial noise of rate `C((m + 1) exRecBound, 3) q ^ 3` on `C`.

**Scope restriction (error correction and wide checks not instantiated; deterministic
acceptance; one level):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReducesE [DecidablePred ecSel]
    (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode) (hacc0 : ecAcc 0 = true)
    (hec : ((gadgets (data ec ecTrack)).ecGadget.restrict
      fun φ => ecAcc fun a => φ.val a.val).IsFTEC tri17.toCSSCode.toStabCode.hat 2)
    (hsizeE : 2 + 1 ≤ Fintype.card {e // ecSel e})
    (C : Circ Out) {m : ℕ} (hm : 2 ≤ m) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((gadgets (data ec ecTrack)).selModelE C m ecSel (acc ec ecTrack) ecAcc)
      (pauliModel C) q (((m + 1) * (gadgets (data ec ecTrack)).exRecBound).choose 3 * q ^ 3) := by
  let : DecidablePred (certificatePE ec ecTrack ecSel ecAcc core hacc0 hec).ecSel :=
    ‹DecidablePred ecSel›
  exact (certificatePE ec ecTrack ecSel ecAcc core hacc0 hec).levelReduces_selModelE hm
    (three_le_card_prep ec ecTrack) hsizeE hC hq

end FTQCLean.Tower.D5
