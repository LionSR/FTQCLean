/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Gadgets

/-!
# Error correction of the Steane gadgets touches every qubit of its block

Every qubit of the code block is acted on by some location of the error-correction fragment of
the Steane gadgets (`Steane.steane_ec_touch`): the transversal `CNOT` from the data block onto
the first ancilla block of the error correction acts on every data qubit.

**Why this matters.** A qubit that waits is acted on by a location of kind `wait`, which fails
like any other location (Gottesman, arXiv:1310.2984, l.95). Every location that is not a
measurement is followed in its rectangle by an error correction of every block it leaves
(`Kind.outArity_of_not_isMeas`), so by this fact every block qubit is touched again within one
rectangle of every encoded location acting on its block. The stretch of time a block qubit stays
idle between two locations of the encoded circuit is then bounded independently of the circuit,
and so is the number of physical waits that fill it.

## Main statements

* `FTQCLean.Tower.Steane.steane_ec_touch`: every block qubit is in the support of some location
  of the error correction.
-/

namespace FTQCLean.Tower.Steane

/-- **Error correction touches every block qubit**: every qubit `b` of the code block is acted on
by some location of the error-correction fragment of the Steane gadgets. This bounds the idle
stretch of a block qubit, which must be filled by wait locations (Gottesman, arXiv:1310.2984,
l.95). -/
theorem steane_ec_touch :
    ∀ b, ∃ e, (Sum.inl b : steane.B ⊕ steane.EAnc) ∈ (steane.ec.op e).support := by
  decide +kernel

end FTQCLean.Tower.Steane
