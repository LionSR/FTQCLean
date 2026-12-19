/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec

/-!
# The preparation gadget is correct (Sections 13.1, 15.3.1)

The gadget of the preparation of a qubit in `|0⟩` is the verified preparation of `|0̄⟩` without
measurement, from single-qubit preparations: with at most one fault the kept block is within
one error of `|0̄⟩`.

## Main statements

* `MFGad.gadOK_prep0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mg_prep size=L route=encL refines the prep (Refine), then vprep_decoded, ver_mem
/-- **The measurement-free verified preparation of `|0̄⟩` is correct with at most one fault**
(Gottesman, Section 13.1 with Section 15.3.1). -/
theorem gadOK_prep0 {bit : W → Bool} (q : W) (h : (prep0 q).Ok bit) :
    GadOK bit (prep0 q) := by
  sorry

end MFGad

end HilbertMB
