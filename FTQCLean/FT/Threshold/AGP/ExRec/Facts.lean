/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.CertRun
import FTQCLean.FT.Threshold.AGP.Malignant.CNOTAlignedCSS
import FTQCLean.FT.Threshold.AGP.ExRec.Layout
import FTQCLean.FT.Threshold.AGP.Compiled.PieceChecks

/-!
# Facts about the certificates of the exRecs of `FT(C)`

The certificate of the exRec of a location of `C` in `FT(C)` (`AGP.Compile.exSpec`) is a CSS
circuit on `126` qubits whose locations act on distinct qubits and measure a qubit only after its
last use; its verifier fields read records only, and the tape does not change its features. Its
data blocks are the blocks `0` and `1` of `7` qubits; except at a measurement no location
measures them, and the leading EC gadgets do not measure them. The syndrome measurement of its EC
gadget of index `k` read in the picture `p` measures the block `ancBase p k`, and the measurement
gadget measures the data block in the picture that sees its basis.

All statements are checked in the kernel on the lists of locations.

## Main statements

* `AGP.Compile.isCSS_exSpec`, `AGP.Compile.isMeasuredLast_exSpec`,
  `AGP.Compile.readsRecords_exSpec`, `AGP.Compile.w_exSpec`: the certificate applies.
* `AGP.Compile.data_unmeasured_exSpec`, `AGP.Compile.input_unmeasured_exSpec`: its data blocks.
* `AGP.Compile.measuredIn_exSpec_ec`, `AGP.Compile.measuredIn_exSpec_meas`: its syndrome and data
  measurements.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.1–8.3,
Figs. 7, 11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.3, Definition 14.7.
-/

namespace AGP

namespace Compile

open OneBlock

variable {Q : Type}

/-- The certificate of an exRec is a CSS circuit on its qubits. -/
theorem isCSS_exSpec (b : Bool) (op : CSSTower.Op Q) : (exSpec b op).IsCSS := by
  cases op
  · exact isCSS_prepSpec b
  · exact isCSS_cnotASpec
  · exact isCSS_measSpec b
  · exact isCSS_restSpec

/-- The certificate of an exRec measures a qubit only after its last use. -/
theorem isMeasuredLast_exSpec (b : Bool) (op : CSSTower.Op Q) : (exSpec b op).IsMeasuredLast := by
  cases op
  · exact isMeasuredLast_prepSpec b
  · exact isMeasuredLast_cnotASpec
  · exact isMeasuredLast_measSpec b
  · exact isMeasuredLast_restSpec

/-- The verifier fields of the certificate read records only, and the tape does not change its
features. -/
theorem readsRecords_exSpec (b : Bool) (op : CSSTower.Op Q) (p : Pic) :
    (exSpec b op).ReadsRecords p := by
  cases op
  · exact readsRecords_prepSpec b p
  · exact readsRecords_cnotASpec p
  · exact readsRecords_measSpec b p
  · exact readsRecords_restSpec p

/-- The data bits of the certificate: the `7` qubits of each block of the location. -/
theorem w_exSpec (b : Bool) (op : CSSTower.Op Q) : (exSpec b op).w = 7 * arity op := by
  cases op <;> cases b <;> rfl

/-- The certificate has `126` qubits, more than its data bits. -/
theorem w_le_Q_exSpec (b : Bool) (op : CSSTower.Op Q) : (exSpec b op).w ≤ (exSpec b op).Q := by
  cases op <;> cases b <;> simp only [exSpec] <;> decide

/-- The leading EC gadgets of the certificate, one for each block read by the location. -/
theorem length_pre_exSpec (b : Bool) (op : CSSTower.Op Q) (hp : op.isPrep = false) :
    (exSpec b op).pre.length = 142 * nIn op := by
  cases op <;> cases b <;> simp_all only [exSpec, nIn, arity, CSSTower.Op.isPrep,
    Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false] <;> decide +kernel

/-- **No location of the certificate measures a data block of the output**: the data blocks of a
location other than a measurement are measured only after the exRec. -/
theorem data_unmeasured_exSpec (b : Bool) (op : CSSTower.Op Q) :
    ∀ t < nOut op, ∀ c < 7, ∀ o ∈ (exSpec b op).pre ++ (exSpec b op).post,
      7 * t + c ∉ o.measured := by
  cases op <;> cases b <;> simp only [exSpec, nOut, arity] <;> decide +kernel

/-- **The leading EC gadgets do not measure the data blocks.** -/
theorem input_unmeasured_exSpec (b : Bool) (op : CSSTower.Op Q) :
    ∀ t < nIn op, ∀ c < 7, ∀ o ∈ (exSpec b op).pre, 7 * t + c ∉ o.measured := by
  cases op <;> cases b <;>
    simp only [exSpec, nIn, arity, CSSTower.Op.isPrep, Bool.false_eq_true, ↓reduceIte] <;>
    decide +kernel

/-- The first location of the EC gadget of index `k` of the exRec of a location with the gadget of
length `g`: the leading EC gadgets first, then the gadget, then the trailing EC gadgets. -/
def ecStart (op : CSSTower.Op Q) (g k : ℕ) : ℕ :=
  if k < nIn op then 142 * k else 142 * nIn op + g + 142 * (k - nIn op)

/-- **The syndrome measurement of an EC gadget of the certificate**: read in the picture `p`, the
location `synBase p + c` of the EC gadget of index `k` measures the qubit `ancBase p k + c`. -/
theorem measuredIn_exSpec_ec (b : Bool) (op : CSSTower.Op Q) (p : Pic) :
    ∀ k < nIn op + nOut op, ∀ c < 7,
      ((exSpec b op).opAt (ecStart op (gadOps b op).length k + synBase p + c)).measuredIn p =
        some (ancBase p k + c) := by
  cases op <;> cases b <;> cases p <;>
    simp only [exSpec, nIn, nOut, arity, CSSTower.Op.isPrep, Bool.false_eq_true, ↓reduceIte,
      gadOps, ecStart] <;> decide +kernel

/-- **The measurement gadget of the certificate** measures the data block, read in the picture
that sees its basis. -/
theorem measuredIn_exSpec_meas (b : Bool) (q : Q) (p : Pic) (hb : p.basis b = false) :
    ∀ c < 7, ((exSpec b (CSSTower.Op.meas q)).opAt (142 + c)).measuredIn p = some c := by
  cases b <;> cases p <;> simp only [exSpec] <;>
    first | decide +kernel | exact absurd hb (by decide)

end Compile

end AGP
