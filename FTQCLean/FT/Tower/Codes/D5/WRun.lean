/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.WData

/-!
# The mirrored run of error correction for `[[17, 1, 5]]`

The mirrored run `CSS.Numbering.runE` of the numbered copy of `D5.ecFrag` (`153` qubits, `680`
instructions) ends in the literal tableau `D5.ecRun` of `FTQCLean.FT.Tower.Codes.D5.WData`, by one
kernel decision. It is the largest single decision of the wide check of error correction and
has a module of its own, so that the memory of its process stays apart from the other checks
(`FTQCLean.FT.Tower.Codes.D5.WCheckE`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 6.4 and
13.1; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`.

## Main statements

* `FTQCLean.Tower.D5.ecRun_eq`: `wNum.runE faceChecks allL = ecRun`.
-/

namespace FTQCLean.Tower.D5

open Reflect

/-- The initial tableau of error correction. -/
abbrev ecS0 : List MP := wNum.ecS0m faceChecks allL

set_option maxHeartbeats 0 in
-- the kernel decision exceeds the default heartbeat budget on Lean v4.37.0-rc2
/-- **The mirrored run of error correction is the literal `D5.ecRun`.** -/
theorem ecRun_eq : wNum.runE faceChecks allL = ecRun := by
  decide +kernel

end FTQCLean.Tower.D5
