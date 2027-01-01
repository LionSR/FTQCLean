/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.FrameCoboundary

/-!
# The failure of an extended rectangle of the postselected `[[4, 2, 2]]` simulation

The extended rectangle of a location `x` of `C` in `FT(C)` (`PostSelC4.Compile.ft`) is its gadget,
the error detections of the links entering it (its *leading* error detections) and those of the
links leaving it (its *trailing* error detections). In one picture, its faults act through their
effects on the logical bits, the parities and the checks of its blocks. This file states, in terms
of these effects, when the extended rectangle *fails* (`PostSelC4.Compile.extFail`).

## Correctness

A block entering `x` is in mode `A` when the location before it is good: then the parity entering
the leading error detection is zero, so its check records the effect of its own faults, and the
logical effect of that error detection is a frame of `x`. It is in mode `B` when the location
before it is bad: its check is arbitrary and its logical effect belongs to that location. A
trailing error detection is kept when the location after it is good (Procedure 14.1). Given that
the checks of the extended rectangle pass (`PostSelC4.Compile.extAcc`), the rectangle is correct
(`PostSelC4.Compile.extOK`) when at every kept output the effect of the gadget on the logical bit
is undone by the frames entering it, and the parity leaving the gadget is zero, so that the next
location sees its input in mode `A`; a measurement is correct when its outcome is. A pair of
locations is malignant when, in some picture, in some modes and with some kept outputs, some faults
at the two locations pass the checks and make the rectangle incorrect.

## Main definitions

* `PostSelC4.Compile.extAcc`, `PostSelC4.Compile.extOK`, `PostSelC4.Compile.extFail`: the checks
  pass, the extended rectangle is correct, it fails.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§5, 6.2, 12.1.3; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Definition 14.7.
-/

open CSSTower

namespace PostSelC4.Compile

variable {Q : Type} [DecidableEq Q]

/-- **The checks of an extended rectangle pass**, in a picture in which a `CNOT` propagates as
`undoOut bb`: the leading error detections in mode `A` (`m`) record nothing, the measurement
records the parity of its block when it is read (`rd`), and the trailing error detections that are
kept record the parity leaving the gadget. The data are the effects of the faults: `pi`, `si` of the
leading error detections on the parity and on the check, `mu` of the gadget on the parity and `so`
of the trailing error detections on the check. -/
def extAcc (bb rd : Bool) (op : CSSTower.Op Q) (m kept pi si mu so : Q → Bool) : Bool :=
  (op.supp.all fun q => !m q || !si q) &&
    match op with
    | .meas q => !rd || !(pi q + mu q)
    | op => op.supp.all fun q => !kept q || !(mu q + undoOut bb op pi q + so q)

/-- **An extended rectangle is correct**: at every kept output the logical effect of the gadget is
undone by the frames entering in mode `A` and the parity leaving the gadget vanishes; the outcome
of a measurement that is read is undone by its frame. -/
def extOK (bb rd : Bool) (op : CSSTower.Op Q) (m kept ti pi la mu : Q → Bool) : Bool :=
  match op with
  | .meas q => !rd || !(la q + (m q && ti q))
  | op => op.supp.all fun q => !kept q ||
      (!(la q + undoOut bb op (fun q' => m q' && ti q') q) && !(mu q + undoOut bb op pi q))

/-- **An extended rectangle fails**: its checks pass and it is not correct. -/
def extFail (bb rd : Bool) (op : CSSTower.Op Q) (m kept ti pi si la mu so : Q → Bool) : Bool :=
  extAcc bb rd op m kept pi si mu so && !extOK bb rd op m kept ti pi la mu

theorem extAcc_meas (bb rd : Bool) (q : Q) (m kept pi si mu so : Q → Bool) :
    extAcc bb rd (.meas q) m kept pi si mu so = ((!m q || !si q) && (!rd || !(pi q + mu q))) := by
  simp [extAcc, Op.supp]

theorem extAcc_of_ne_meas {bb rd : Bool} {op : CSSTower.Op Q} (h : ∀ q, op ≠ .meas q)
    (m kept pi si mu so : Q → Bool) :
    extAcc bb rd op m kept pi si mu so = ((op.supp.all fun q => !m q || !si q) &&
      op.supp.all fun q => !kept q || !(mu q + undoOut bb op pi q + so q)) := by
  cases op with
  | meas q => exact absurd rfl (h q)
  | _ => rfl

theorem extOK_meas (bb rd : Bool) (q : Q) (m kept ti pi la mu : Q → Bool) :
    extOK bb rd (.meas q) m kept ti pi la mu = (!rd || !(la q + (m q && ti q))) :=
  rfl

theorem extOK_of_ne_meas {bb rd : Bool} {op : CSSTower.Op Q} (h : ∀ q, op ≠ .meas q)
    (m kept ti pi la mu : Q → Bool) :
    extOK bb rd op m kept ti pi la mu = op.supp.all fun q => !kept q ||
      (!(la q + undoOut bb op (fun q' => m q' && ti q') q) && !(mu q + undoOut bb op pi q)) := by
  cases op with
  | meas q => exact absurd rfl (h q)
  | _ => rfl

/-- **Without faults an extended rectangle does not fail.** -/
theorem extFail_zero (bb rd : Bool) (op : CSSTower.Op Q) (m kept : Q → Bool) :
    extFail bb rd op m kept 0 0 0 0 0 0 = false := by
  cases op <;> cases bb <;> simp [extFail, extAcc, extOK, undoOut, Op.supp, Bool.zero_eq_false]

/-- The checks of an extended rectangle read the trailing error detections only at the kept
outputs. -/
theorem extAcc_congr {bb rd : Bool} {op : CSSTower.Op Q} {m kept pi si mu so so' : Q → Bool}
    (h : ∀ q, kept q = true → so q = so' q) :
    extAcc bb rd op m kept pi si mu so = extAcc bb rd op m kept pi si mu so' := by
  by_cases hm : ∃ q, op = .meas q
  · obtain ⟨q, rfl⟩ := hm
    rw [extAcc_meas, extAcc_meas]
  · push Not at hm
    rw [extAcc_of_ne_meas hm, extAcc_of_ne_meas hm]
    congr 1
    refine congrArg (List.all _) (funext fun q => ?_)
    cases hk : kept q
    · rfl
    · rw [h q hk]


end PostSelC4.Compile
