/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15ECIndB

/-!
# The kernel check of error correction of `Q_4` on its seven logical qubits

The Boolean check of the fault-free error-correction fragment of the register gadgets
(`CSS.WNumbering.ecOKR`) of the `[[15, 7, 3]]` quantum Hamming code `Q_4` (Yamasaki–Koashi,
arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its `K_{r_l}` logical qubits; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 12.4), evaluated by the kernel
in pieces small enough for its memory: the run (`FTQCLean.FT.Tower.Hamming.Q15ECRun`), the
encoded input (`FTQCLean.FT.Tower.Hamming.Q15ECIndA`, `FTQCLean.FT.Tower.Hamming.Q15ECIndB`),
and here the detector check on six slices of nine parities (`Q15.detOK_ec`) and the
factorization once (`Q15.certOK_ec`).

## Main statements

* `FTQCLean.Tower.Hamming.Q15.ecOKR_q15`: the check.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open Reflect CSS.Numbering _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The detectors and the factorization -/

set_option maxRecDepth 100000 in
/-- The parities `0` to `8` of `Q15.dEC` are detectors. -/
theorem det0 : ((dEC.drop 0).take 9).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The parities `9` to `17` of `Q15.dEC` are detectors. -/
theorem det1 : ((dEC.drop 9).take 9).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The parities `18` to `26` of `Q15.dEC` are detectors. -/
theorem det2 : ((dEC.drop 18).take 9).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The parities `27` to `35` of `Q15.dEC` are detectors. -/
theorem det3 : ((dEC.drop 27).take 9).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The parities `36` to `44` of `Q15.dEC` are detectors. -/
theorem det4 : ((dEC.drop 36).take 9).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The parities `45` to `51` of `Q15.dEC` are detectors. -/
theorem det5 : (dEC.drop 45).all
    (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  decide +kernel

/-- **The parities `Q15.dEC` are detectors of error correction.** -/
theorem detOK_ec :
    dEC.all (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true := by
  show (dEC.drop 0).all
      (fun d => detCheck (wnum.eposR 7) ecT438 d (detSearchW ecT438 d)) = true
  refine all_drop_step _ _ (n := 9) det0 ?_
  refine all_drop_step _ _ (n := 9) det1 ?_
  refine all_drop_step _ _ (n := 9) det2 ?_
  refine all_drop_step _ _ (n := 9) det3 ?_
  refine all_drop_step _ _ (n := 9) det4 ?_
  exact det5

set_option maxRecDepth 100000 in
/-- **The factorization of error correction** through its output. -/
theorem certOK_ec : checkCert (wnum.eposR 7) wnum.eAncN ecT438 ecT0 0
    (searchW (wnum.eposR 7) wnum.eAncN ecT438 ecT0) = true := by
  decide +kernel

/-- **The check of error correction of `Q_4`** on its seven logical qubits (Gottesman,
Section 12.4), with the parities `Q15.dEC` of the rule `Q15.ruleEC`. -/
theorem ecOKR_q15 : wnum.ecOKR hK chk lgl dEC = true := by
  unfold CSS.WNumbering.ecOKR CSS.WNumbering.ecDetOKR
  rw [ecS0_eq, HER_eq, runER_eq, indOK_ec, detOK_ec, certOK_ec]
  rfl


end FTQCLean.Tower.Hamming.Q15
