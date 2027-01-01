/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15SweepOps
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepSweep

/-!
# Segment `[126, 189)` of the single faults of the preparation of `|0̄…0̄⟩` of `Q_4`

The backward sweep of the signatures of single faults of the preparation of `|0̄…0̄⟩` of the
`[[15, 7, 3]]` quantum Hamming code `Q_4` (Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets";
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.4) on the instructions
`126` to `188`, with the test of the signatures, decided by the kernel.
-/

namespace FTQCLean.Tower.Hamming.Q15

open Reflect _root_.FTQCLean.Tower.Hamming.Gadgets

set_option maxRecDepth 100000 in
/-- **The test of the segment `[126, 189)`.** -/
theorem zeroSeg3 :
    segOK zeroFs goodP (prepZero 4) 126 189 gZero126 (zeroFs.map Prod.fst) = true := by
  decide +kernel

end FTQCLean.Tower.Hamming.Q15
