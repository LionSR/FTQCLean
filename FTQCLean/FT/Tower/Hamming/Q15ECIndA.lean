/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15ECRun

/-!
# The encoded input of error correction of `Q_4`, first half

The generators `0` to `63` of the initial tableau `Q15.ecT0` of error correction of the
`[[15, 7, 3]]` quantum Hamming code `Q_4` fix the encoded input (the check `CSS.Numbering.indOK`
of `CSS.WNumbering.ecOKR`; Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Section 12.4), decided by the kernel on four slices of sixteen generators.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.ind0`, …, `FTQCLean.Tower.Hamming.Q15.ind3`: the slices.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open Reflect CSS.Numbering _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The checks -/

set_option maxRecDepth 100000 in
/-- The generators `0` to `15` of the initial tableau fix the input. -/
theorem ind0 : indOK (wnum.eposR 7) ecH ((ecT0.drop 0).take 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The generators `16` to `31` of the initial tableau fix the input. -/
theorem ind1 : indOK (wnum.eposR 7) ecH ((ecT0.drop 16).take 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The generators `32` to `47` of the initial tableau fix the input. -/
theorem ind2 : indOK (wnum.eposR 7) ecH ((ecT0.drop 32).take 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The generators `48` to `63` of the initial tableau fix the input. -/
theorem ind3 : indOK (wnum.eposR 7) ecH ((ecT0.drop 48).take 16) = true := by
  decide +kernel

end FTQCLean.Tower.Hamming.Q15
