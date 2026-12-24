/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTAligned
import FTQCLean.FT.Threshold.AGP.CSSFrameFaults
import FTQCLean.FT.Threshold.AGP.CSSDecoderChecks

/-!
# The aligned `CNOT` exRec as a CSS circuit

The facts about the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`) that its companions with
switch locations have in `AGP/CSSRun`, `AGP/CSSFrameFaults` and `AGP/CSSDecoderChecks`: its
locations act on distinct qubits below `126`, it measures each qubit last, and its decoder reads the
records in both pictures. The tape checks run in the kernel on blocks of `32` locations.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.isCSS_cnotASpec`: the aligned `CNOT` exRec is a CSS circuit.
* `AGP.OneBlock.isMeasuredLast_cnotASpec`: it measures each qubit last.
* `AGP.OneBlock.readsRecords_cnotASpec`: its decoder reads the records.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace AGP

open FrameCircuit

namespace OneBlock

/-- The aligned `CNOT` exRec is a CSS circuit on the qubits `0, …, 125`. -/
theorem isCSS_cnotASpec : cnotASpec.IsCSS := by decide +kernel

/-- The aligned `CNOT` exRec measures each qubit last. -/
theorem isMeasuredLast_cnotASpec : cnotASpec.IsMeasuredLast :=
  (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- Blocks `0, …, 4` of the tape check of the aligned `CNOT` exRec, in the `X`
picture. -/
theorem tapeCheckOn_cnotASpec_X0 :
    ∀ a < 5, cnotASpec.tapeCheckOn .X (fsig (cnotASpec.feats .X)) (32 * (5 * 0 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `5, …, 9` of the tape check of the aligned `CNOT` exRec, in the `X`
picture. -/
theorem tapeCheckOn_cnotASpec_X1 :
    ∀ a < 5, cnotASpec.tapeCheckOn .X (fsig (cnotASpec.feats .X)) (32 * (5 * 1 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `10, …, 14` of the tape check of the aligned `CNOT` exRec, in the `X`
picture. -/
theorem tapeCheckOn_cnotASpec_X2 :
    ∀ a < 5, cnotASpec.tapeCheckOn .X (fsig (cnotASpec.feats .X)) (32 * (5 * 2 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `15, …, 19` of the tape check of the aligned `CNOT` exRec, in the `X`
picture. -/
theorem tapeCheckOn_cnotASpec_X3 :
    ∀ a < 5, cnotASpec.tapeCheckOn .X (fsig (cnotASpec.feats .X)) (32 * (5 * 3 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `0, …, 4` of the tape check of the aligned `CNOT` exRec, in the `Z`
picture. -/
theorem tapeCheckOn_cnotASpec_Z0 :
    ∀ a < 5, cnotASpec.tapeCheckOn .Z (fsig (cnotASpec.feats .Z)) (32 * (5 * 0 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `5, …, 9` of the tape check of the aligned `CNOT` exRec, in the `Z`
picture. -/
theorem tapeCheckOn_cnotASpec_Z1 :
    ∀ a < 5, cnotASpec.tapeCheckOn .Z (fsig (cnotASpec.feats .Z)) (32 * (5 * 1 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `10, …, 14` of the tape check of the aligned `CNOT` exRec, in the `Z`
picture. -/
theorem tapeCheckOn_cnotASpec_Z2 :
    ∀ a < 5, cnotASpec.tapeCheckOn .Z (fsig (cnotASpec.feats .Z)) (32 * (5 * 2 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `15, …, 19` of the tape check of the aligned `CNOT` exRec, in the `Z`
picture. -/
theorem tapeCheckOn_cnotASpec_Z3 :
    ∀ a < 5, cnotASpec.tapeCheckOn .Z (fsig (cnotASpec.feats .Z)) (32 * (5 * 3 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- The decoder of the aligned `CNOT` exRec reads the records. -/
theorem readsRecords_cnotASpec (p : Pic) : cnotASpec.ReadsRecords p := by
  refine ⟨by cases p <;> decide +kernel, .inl (Spec.tapeInv_of_chunks 32 (5 * 4)
    (by decide +kernel) (Spec.forall_lt_mul_of_blocks fun j hj => ?_))⟩
  cases p <;> interval_cases j
  exacts [tapeCheckOn_cnotASpec_X0, tapeCheckOn_cnotASpec_X1, tapeCheckOn_cnotASpec_X2,
    tapeCheckOn_cnotASpec_X3, tapeCheckOn_cnotASpec_Z0, tapeCheckOn_cnotASpec_Z1,
    tapeCheckOn_cnotASpec_Z2, tapeCheckOn_cnotASpec_Z3]

end OneBlock

end AGP
