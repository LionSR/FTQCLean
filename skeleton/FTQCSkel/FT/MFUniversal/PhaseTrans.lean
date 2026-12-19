/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadSpec

/-!
# The transversal phase gate and its bitwise control are correct (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 288–289): a Clifford gate conditioned on a classical result is
performed transversally, the copy `i` of the repetition code of the result controlling the
gate on the qubit `i`. For the 7-qubit code the transversal phase gate is the inverse of the
logical one (Section 13.1), so the gadget of the power `S^j` of the phase gate, controlled by
at most one bit, is the power `S^{-j}` on every qubit of the block, the qubit `i` controlled
by the copy `i` of the bit.

## Main statements

* `MFGad.gadL_cphase`, `MFGad.mfGad_gad_cphase`: the locations of the gadget.
* `MFGad.gadOK_phase`: the transversal phase gate is correct with at most one fault.
* `MFGad.gadOK_cphaseBit`: so is the phase gate controlled bitwise by a block of bits.
* `MFGad.gadOK_cphase`: both cases.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Section 13.1, Definitions 10.10, 10.11, 10.17,
10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a power of the phase gate** (Gottesman, Sections 13.1, 15.3.1): the inverse
power on the qubit `i` of the block, controlled by the copy `i` of the bit, for every `i`. -/
theorem gadL_cphase (c : Option W) (q : W) (j : ZMod 4) :
    gadL (WLoc.cphase c q j) =
      (List.finRange 7).map fun i => WLoc.cphase (c.map (col i)) (q, dW i) (-j) :=
  rfl

omit [Fintype W] [DecidableEq W] in
/-- The location `l` of the gadget of a power of the phase gate, for `l < 7`: the inverse
power on the qubit `l` of the block, controlled by the copy `l` of the bit. -/
theorem mfGad_gad_cphase (c : Option W) (q : W) (j : ZMod 4) (l : Fin 7) :
    (mfGad W).gad (WLoc.cphase c q j) l = WLoc.cphase (c.map (col l)) (q, dW l) (-j) := by
  change (gadL (WLoc.cphase c q j)).getD l (WLoc.idle ∅) = _
  rw [gadL_cphase, List.getD_eq_getElem _ _ (by simp)]
  simp

-- SKEL unit=g15.mp_trans size=L route=as gadOK_had: (S^{-j})^{⊗7} is S̄^j on the code; X_i to Y_i
/-- **The transversal phase gate is correct with at most one fault** (Gottesman, Section 13.1):
the power `S^{-j}` on the seven qubits of the block is the logical power `S^j`. -/
theorem gadOK_phase {bit : W → Bool} (q : W) (j : ZMod 4)
    (h : (WLoc.cphase none q j).Ok bit) : GadOK bit (WLoc.cphase none q j) := by
  sorry

-- SKEL unit=g15.mp_trans size=L route=as gadOK_cpauli: copy i controls S^{-j} on qubit i
/-- **The phase gate controlled bitwise by a block of bits is correct with at most one fault**
(Gottesman, Section 15.3.1, pp. 288–289): the copy `i` of the bit controls the power `S^{-j}`
on the qubit `i`; a wrong copy leaves an error on one qubit. -/
theorem gadOK_cphaseBit {bit : W → Bool} (c q : W) (j : ZMod 4)
    (h : (WLoc.cphase (some c) q j).Ok bit) : GadOK bit (WLoc.cphase (some c) q j) := by
  sorry

/-- **The gadget of a power of the phase gate, controlled by at most one bit, is correct with
at most one fault.** -/
theorem gadOK_cphase {bit : W → Bool} (c : Option W) (q : W) (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) : GadOK bit (WLoc.cphase c q j) := by
  cases c with
  | none => exact gadOK_phase q j h
  | some c => exact gadOK_cphaseBit c q j h

end MFGad

end HilbertMB
