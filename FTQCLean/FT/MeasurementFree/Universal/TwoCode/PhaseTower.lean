/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Tower
import FTQCLean.FT.MeasurementFree.Universal.Magic.PhaseInject
/-!
# Phase gates in the measurement-free threshold (Section 15.3.1)

Gottesman, Section 15.3.1 with Theorem 10.4: by `MFGad.toleratesRate_mfTower`,
the tower of compilations with the
measurement-free gadgets tolerates every rate below one threshold, for circuits whose gates
are `CNOT`, `H`, the powers of the phase gate `S`, reversible gates on bits, copies of qubits
onto fresh bits, and Pauli gates and powers of `S` controlled by bits. The gadget of a phase
gate controlled by a bit is transversal, the copy `i` of the repetition code of the bit
controlling the qubit `i` (pp. 288–289).

The locations of a magic state injection (`MFGad.injL`) are among them: a circuit whose input
holds magic states `T|+⟩` on some qubits may apply the gate `T` (`MFGad.exists_injT_eq`), and
its tower tolerates the same rates.

**Restrictions.** Distance 3; preparations of single qubits in `|0⟩` (the magic states are
part of the input state of the circuit, encoded exactly at every level of the tower); a phase
gate is controlled by at most one bit; the final readout of all wires is ideal.

## Main statements

* `MFGad.cphase_mem_mfDom`: the powers of the phase gate have gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Theorems 10.4, 14.7, eq. (14.50).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- A well-typed power of the phase gate, controlled by at most one bit, has a measurement-free
gadget. -/
theorem cphase_mem_mfDom {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}
    {c : Option W} {q : W} {j : ZMod 4} (h : (WLoc.cphase c q j).Ok bit) :
    WLoc.cphase c q j ∈ mfDom bit :=
  ⟨h, fun _ _ e => nomatch e⟩

end MFGad

end HilbertMB
