/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec

/-!
# The copy gadget is correct (Section 15.3.1, Figure 15.4)

The gadget of the copy of a qubit onto a fresh bit: a verified `|0̄⟩`, the transversal `CNOT`
from the data, the copies of the ancilla into seven private records, and the Hamming decoding
of each record. With at most one fault every record but one decodes to the logical value, the
data block is within one error, and the block of the bit within one error of the repeated
value.

## Main statements

* `MFGad.gadOK_copy`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mg_copy size=L route=verified ancilla; CNOTs = logical copy; decodeBit per record
/-- **The measurement-free copy of a qubit onto a bit is correct with at most one fault**
(Gottesman, Section 15.3.1, Figure 15.4). -/
theorem gadOK_copy {bit : W → Bool} (q c : W) (h : (WLoc.copy q c).Ok bit) :
    GadOK bit (WLoc.copy q c) := by
  sorry

end MFGad

end HilbertMB
