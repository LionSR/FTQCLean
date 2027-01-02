/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.ECGadgets
import FTQCLean.FT.Noise.FreshAncillas.FreshAncilla
import FTQCLean.FT.Threshold.AGP.Malignant.CNOTExRec
import FTQCLean.Codes.Quantum.Small.SteaneLabels

/-!
# Local copies of the binary-label Hamming matrix

Several fault-tolerance files define the parity-check matrix of the `[7, 4, 3]` Hamming code in
the binary-label convention (the column of position `i` is the binary expansion of `i + 1`)
for their own use. This file identifies each copy with `Hamming743.labelMatrix`, and through
`Hamming743.labelMatrix_eq_submatrix` with Gottesman's matrix (4.6) with the positions and rows
reversed.

## Main statements

* `Steane713.labelBit_eq`: the labels of the flag and time-varying Steane circuits
  (`FTQCLean.FT.Gadget.ECGadgets`).
* `CoherentCorrection.hammingChecks_eq`: the checks of the fresh-ancilla memory
  (`FTQCLean.FT.Noise.FreshAncillas.FreshAncilla`).
* `AGP.ofNatBit_syn`: the packed syndrome of the AGP malignant-pair count
  (`FTQCLean.FT.Threshold.AGP.Malignant.CNOTExRec`, AGP eq. (60)), bit by bit, on words of seven
  bits.
-/

open Matrix

/-- `Steane713.labelBit q j` is the entry `(j, q)` of the binary-label Hamming matrix. -/
theorem Steane713.labelBit_eq (q : Fin 7) (j : Fin 3) :
    Steane713.labelBit q j = Hamming743.labelMatrix j q := by
  revert q j
  decide

/-- `Steane713.labelBit` is Gottesman's matrix (4.6) with the positions and rows reversed. -/
theorem Steane713.labelBit_eq_checkMatrix (q : Fin 7) (j : Fin 3) :
    Steane713.labelBit q j = Hamming743.checkMatrix j.rev q.rev := by
  rw [labelBit_eq, Hamming743.labelMatrix_apply_rev]

/-- The checks of the fresh-ancilla memory are the binary-label Hamming matrix. -/
theorem CoherentCorrection.hammingChecks_eq :
    CoherentCorrection.hammingChecks = Hamming743.labelMatrix :=
  rfl

/-- The packed syndrome `AGP.syn` of a word of seven bits has, as bit `k`, the entry `k` of the
binary-label syndrome of the word (AGP eq. (60)). -/
theorem AGP.ofNatBit_syn : ∀ w < 128, ∀ k : Fin 3,
    F2.ofNatBit (AGP.syn w) k.val =
      (Hamming743.labelMatrix *ᵥ fun i : Fin 7 => F2.ofNatBit w i.val) k := by
  decide +kernel
