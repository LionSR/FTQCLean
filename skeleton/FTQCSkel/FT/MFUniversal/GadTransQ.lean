/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec

/-!
# The transversal gates on qubits are correct (Section 15.3.1)

The gadgets of `idle`, `cnot` and `had` act column by column on the data wires. A fault in the
column `i` leaves an error on the qubit `i` of the blocks of the location; the 7-qubit code
corrects one error, and `CNOT` and `H` are transversal for it (Gottesman, Section 13.1).

## Main statements

* `MFGad.gadOK_idle`, `MFGad.gadOK_cnot`, `MFGad.gadOK_had`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mg_trq size=M route=columns commute with the Steane filter up to weight; fDec
/-- **The transversal wait of qubits is correct with at most one fault.** -/
theorem gadOK_idle {bit : W → Bool} (S : Finset W) (h : (WLoc.idle S).Ok bit) :
    GadOK bit (WLoc.idle S) := by
  sorry

-- SKEL unit=g15.mg_trq size=L route=transversal CNOT maps X_i⊗1 to X_i⊗X_i: one error per block
/-- **The transversal `CNOT` is correct with at most one fault** (Gottesman, Section 13.1). -/
theorem gadOK_cnot {bit : W → Bool} (a b : W) (h : (WLoc.cnot a b).Ok bit) :
    GadOK bit (WLoc.cnot a b) := by
  sorry

-- SKEL unit=g15.mg_trq size=L route=transversal H exchanges X_i and Z_i; H̄ on the code space
/-- **The transversal Hadamard gate is correct with at most one fault** (Gottesman,
Section 13.1). -/
theorem gadOK_had {bit : W → Bool} (a : W) (h : (WLoc.had a).Ok bit) :
    GadOK bit (WLoc.had a) := by
  sorry

end MFGad

end HilbertMB
