/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15ECCheck

/-!
# The kernel checks of the fault-free register fragments of `Q_4`

The Boolean checks of the fault-free fragments of the register gadgets
(`CSS.WNumbering.kindOKR`, `CSS.WNumbering.ecOKR`) evaluated by the kernel for the
`[[15, 7, 3]]` quantum Hamming code `Q_4` on its seven logical qubits (Yamasaki–Koashi,
arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its `K_{r_l}` logical qubits; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Sections 6.4 and 13.1), on the wide
numbering `Q15.wnum`:

* the checks of the code are the four rows of the Hamming matrix (`Q15.chk`), the logical
  operators are the supports of the seven logical masks (`Q15.lgl`);
* the parities that the rules of the preparations read are the classes of the two check blocks
  (`Q15.dZero`, positions `144` and `174`); those of error correction are the syndromes of the
  two syndrome blocks and the classes of the four verification blocks (`Q15.dEC`).

Each kind is one kernel decision (`decide +kernel`). Measured with the module built alone on a
shared machine: the eight decisions take about `195 s` of kernel time in total (from about
`15 s` for the wait to about `70 s` for a measurement), with a peak of about `9.3 GB`. The check
of error correction is in `FTQCLean.FT.Tower.Codes.Hamming.Q15ECCheck`, imported here so that the
two modules are built one after the other.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.kindOKR_q15`: the checks of the gate fragments.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open Reflect

/-! ### The checks -/

set_option maxRecDepth 100000 in
/-- The check of the wait. -/
theorem kindOKR_wait : wnum.kindOKR hK chk lgl dZero dZero .wait = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of `H`. -/
theorem kindOKR_H : wnum.kindOKR hK chk lgl dZero dZero .H = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of `S`, which uses the weights `1 mod 4` of the logical masks. -/
theorem kindOKR_S : wnum.kindOKR hK chk lgl dZero dZero .S = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of `CNOT`. -/
theorem kindOKR_cnot : wnum.kindOKR hK chk lgl dZero dZero .cnot = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of the measurement of `Z`. -/
theorem kindOKR_measZ : wnum.kindOKR hK chk lgl dZero dZero .measZ = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of the measurement of `X`. -/
theorem kindOKR_measX : wnum.kindOKR hK chk lgl dZero dZero .measX = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of the preparation of `|0̄…0̄⟩`. -/
theorem kindOKR_prep0 : wnum.kindOKR hK chk lgl dZero dZero .prep0 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The check of the preparation of `|+̄…+̄⟩`. -/
theorem kindOKR_prepPlus : wnum.kindOKR hK chk lgl dZero dZero .prepPlus = true := by
  decide +kernel

/-- **The checks of the gate fragments of `Q_4`**, for every kind (Gottesman, Section 13.1). -/
theorem kindOKR_q15 (k : Kind) : wnum.kindOKR hK chk lgl dZero dZero k = true := by
  cases k
  case prep0 => exact kindOKR_prep0
  case prepPlus => exact kindOKR_prepPlus
  case wait => exact kindOKR_wait
  case H => exact kindOKR_H
  case S => exact kindOKR_S
  case cnot => exact kindOKR_cnot
  case measZ => exact kindOKR_measZ
  case measX => exact kindOKR_measX

end FTQCLean.Tower.Hamming.Q15
