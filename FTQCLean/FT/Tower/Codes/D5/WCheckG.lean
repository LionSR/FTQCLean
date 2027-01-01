/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.WCheckE

/-!
# The wide finite checks of the gate fragments of `[[17, 1, 5]]`

The checks `CSS.WNumbering.kindOK` of the numbered copies of the gate fragments of
`D5.data D5.ecFrag D5.ecTrack` (up to `87` qubit numbers), one kernel decision per kind, with
the initial tableaux checked through `D5.indOK_eq_all`. The preparations read no parity of their
record (`dZero = dPlus = []`): their rule tracks the propagated frame only, and the check
`certOK` shows that the fault-free verified preparation outputs `|0̄⟩` (resp. `|+̄⟩`) on every
detector-consistent record. The module imports `FTQCLean.FT.Tower.Codes.D5.WCheckE` only to be built
after it, so that the two heavy modules never run at the same time.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4 and
13.1; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`.

## Main statements

* `FTQCLean.Tower.D5.kindOK_wNum`: `wNum.kindOK faceChecks allL [] [] k = true` for every kind.
-/

set_option Elab.async false

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS

theorem kindOK_wait : wNum.kindOK faceChecks allL [] [] .wait = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_H : wNum.kindOK faceChecks allL [] [] .H = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_S : wNum.kindOK faceChecks allL [] [] .S = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_cnot : wNum.kindOK faceChecks allL [] [] .cnot = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_measZ : wNum.kindOK faceChecks allL [] [] .measZ = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_measX : wNum.kindOK faceChecks allL [] [] .measX = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_prep0 : wNum.kindOK faceChecks allL [] [] .prep0 = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

theorem kindOK_prepPlus : wNum.kindOK faceChecks allL [] [] .prepPlus = true := by
  simp only [WNumbering.kindOK, indOK_eq_all]
  decide +kernel

/-- **The wide finite checks of the gate fragments** (`CSS.WNumbering.kindOK`). -/
theorem kindOK_wNum (k : Kind) : wNum.kindOK faceChecks allL [] [] k = true := by
  cases k
  · exact kindOK_prep0
  · exact kindOK_prepPlus
  · exact kindOK_wait
  · exact kindOK_H
  · exact kindOK_S
  · exact kindOK_cnot
  · exact kindOK_measZ
  · exact kindOK_measX

end FTQCLean.Tower.D5
