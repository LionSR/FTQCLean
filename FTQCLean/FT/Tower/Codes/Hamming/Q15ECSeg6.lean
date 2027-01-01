/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15SweepOps
import FTQCLean.FT.Tower.Codes.Hamming.Q15ECSweep

/-!
# Segment `[365, 438)` of the single faults of error correction of `Q_4`

The backward sweep of the signatures of single faults of error correction of the `[[15, 7, 3]]`
quantum Hamming code `Q_4` (Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 12.4) on the instructions `365` to
`437`, with the test of the signatures, decided by the kernel.
-/

namespace FTQCLean.Tower.Hamming.Q15

open Reflect _root_.FTQCLean.Tower.Hamming.Gadgets

set_option maxRecDepth 100000 in
/-- **The test of the segment `[365, 438)`.** -/
theorem ecSeg6 :
    segOK ecFs goodEC (ecList 4) 365 438 gEC365 (ecFs.map Prod.fst) = true := by
  decide +kernel

end FTQCLean.Tower.Hamming.Q15
