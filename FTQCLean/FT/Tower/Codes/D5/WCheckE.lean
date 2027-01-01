/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.WRun
import FTQCLean.FT.Tower.Codes.D5.WSplit

/-!
# The wide finite check of error correction for `[[17, 1, 5]]`

The check `CSS.WNumbering.ecOK` of the numbered copy of `D5.ecFrag` (`153` qubits, `680`
instructions), decided by the kernel in pieces (`FTQCLean.FT.Tower.Codes.D5.WSplit`):

* the mirrored run `CSS.Numbering.runE` ends in the literal tableau `D5.ecRun`
  (`D5.ecRun_eq`, in `FTQCLean.FT.Tower.Codes.D5.WRun`);
* the initial tableau fixes the encoded input (`D5.ecInd_ok`);
* the parities `D5.dEC` read by the rule are detectors (`D5.ecDet_ok`);
* the search returns the literal certificate `D5.ecCert` (`D5.ecSearch_eq`), and the
  certificate passes its check (`D5.ecCert_ok`).

The literals are not trusted: each is the value of the computation it replaces, by a kernel
decision. The module elaborates its kernel decisions one after another (`Elab.async false`), so
the memory of one decision bounds the memory of the module.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4,
12.3.1 and 13.1; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`.

## Main statements

* `FTQCLean.Tower.D5.ecOK_wNum`: `wNum.ecOK faceChecks allL dEC = true`.
-/

set_option Elab.async false

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS

/-- **The initial tableau of error correction fixes its encoded input.** -/
theorem ecInd_ok : CSS.Numbering.indOK wNum.epos (wNum.HE faceChecks allL) ecS0 = true := by
  rw [indOK_eq_all]
  decide +kernel

/-- **The parities read by the rule of error correction are detectors.** -/
theorem ecDet_ok : wNum.ecDetOK faceChecks allL dEC = true := by
  unfold WNumbering.ecDetOK
  rw [ecRun_eq]
  decide +kernel

theorem ecSearch_dg : (searchW wNum.epos wNum.eAncN ecRun ecS0).dg = ecCert.dg := by
  decide +kernel

theorem ecSearch_tr : (searchW wNum.epos wNum.eAncN ecRun ecS0).tr = ecCert.tr := by
  decide +kernel

theorem ecSearch_rd : (searchW wNum.epos wNum.eAncN ecRun ecS0).rd = ecCert.rd := by
  decide +kernel

theorem ecSearch_ab : (searchW wNum.epos wNum.eAncN ecRun ecS0).ab = ecCert.ab := by
  decide +kernel

theorem ecSearch_rep : (searchW wNum.epos wNum.eAncN ecRun ecS0).rep = ecCert.rep := by
  decide +kernel

/-- **The search of error correction returns the literal certificate `D5.ecCert`.** -/
theorem ecSearch_eq : searchW wNum.epos wNum.eAncN ecRun ecS0 = ecCert :=
  certData_ext ecSearch_dg ecSearch_tr ecSearch_rd ecSearch_ab ecSearch_rep

/-- **The certificate of error correction passes its check.** -/
theorem ecCert_ok : checkCert wNum.epos wNum.eAncN ecRun ecS0 0 ecCert = true := by
  decide +kernel

/-- **The wide finite check of error correction** (`CSS.WNumbering.ecOK`). -/
theorem ecOK_wNum : wNum.ecOK faceChecks allL dEC = true := by
  unfold WNumbering.ecOK
  rw [ecInd_ok, ecDet_ok, ecRun_eq, ecSearch_eq, ecCert_ok]
  rfl

end FTQCLean.Tower.D5
