/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec

/-!
# The transversal gates on bits and the controlled Pauli gates are correct

The gadgets of `hold`, `reset`, `bgate` and `cpauli` act column by column on the data wires:
the copy `i` of every bit, and the qubit `i` of the block of the target. A fault in the column
`i` changes the copy `i` of the bits and leaves an error on the qubit `i`; the repetition code
of seven bits and the 7-qubit code correct one error.

## Main statements

* `MFGad.gadOK_hold`, `MFGad.gadOK_reset`, `MFGad.gadOK_bgate`, `MFGad.gadOK_cpauli`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mg_trb size=M route=columns diagonal in the bits; majority of 7 unchanged
/-- **The transversal wait of bits is correct with at most one fault.** -/
theorem gadOK_hold {bit : W → Bool} (S : Finset W) (h : (WLoc.hold S).Ok bit) :
    GadOK bit (WLoc.hold S) := by
  sorry

-- SKEL unit=g15.mg_trb size=M route=reset of every copy; the fault column is one error
/-- **The transversal reset of a bit is correct with at most one fault.** -/
theorem gadOK_reset {bit : W → Bool} (c : W) (h : (WLoc.reset c).Ok bit) :
    GadOK bit (WLoc.reset c) := by
  sorry

-- SKEL unit=g15.mg_trb size=L route=g on every column: repMap conjugates it to g on the value
/-- **The transversal reversible gate on bits is correct with at most one fault**: the gate
acts on the copy `i` of its bits for every `i`. -/
theorem gadOK_bgate {bit : W → Bool} (S : Finset W) (g : Equiv.Perm (Lab S))
    (h : (WLoc.bgate S g).Ok bit) : GadOK bit (WLoc.bgate S g) := by
  sorry

-- SKEL unit=g15.mg_trb size=L route=copy i controls the Pauli on qubit i: X̄^a Z̄^b transversal
/-- **The bitwise controlled Pauli gate is correct with at most one fault** (Gottesman,
Section 15.3.1): the copy `i` of the bits controls the Pauli on the qubit `i`. -/
theorem gadOK_cpauli {bit : W → Bool} (S : Finset W) (q : W) (a b : Lab S → F2)
    (h : (WLoc.cpauli S q a b).Ok bit) : GadOK bit (WLoc.cpauli S q a b) := by
  sorry

end MFGad

end HilbertMB
