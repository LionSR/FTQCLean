/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15ECBasis

/-!
# Piece 5 of the basis errors of the input of error correction of `Q_4`

The test `Q15.inSynOK` of the basis errors `X_j`, `Z_j` of the input block of error correction of
the `[[15, 7, 3]]` quantum Hamming code `Q_4` (Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 12.4) for the qubits `j` of the piece `Q15.inPiece 4`, decided by the
kernel.
-/

namespace FTQCLean.Tower.Hamming.Q15

open _root_.FTQCLean.Tower.Hamming.Gadgets

set_option maxRecDepth 100000 in
/-- **The test of the basis errors on the qubits `12` to `14`.** -/
theorem inSynOK_piece4 : (inPiece 4).all inSynOK = true := by
  decide +kernel

end FTQCLean.Tower.Hamming.Q15
