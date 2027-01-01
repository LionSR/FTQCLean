/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragGad
/-!
# Circuits with preparations of magic states (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 290–291) with Section 13.5: the circuits of a measurement-free
universal protocol are circuits with classical wires whose locations are `CNOT`, `H`, powers of
the phase gate `S`, reversible gates on bits, copies of qubits onto fresh bits, Pauli gates and
powers of `S` controlled by bits, preparations of `|0⟩`, and preparations of the magic state `T|+⟩`
(`MFGad.prepT`). The locations of a magic state injection (`MFGad.injL`) are among them.

The towers of compilations of such a circuit are in `FTQCLean.FT.MeasurementFree.General.Kit.Tower`,
for any kit of gadgets, and in `FTQCLean.FT.MeasurementFree.General.Kit.Steane`, for the 7-qubit
code.

## Main definitions

* `MFGad.LvlT`: circuits with preparations of magic states.
* `MFGad.LvlT.isT`: the preparations of magic states among the locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **A circuit with classical wires and preparations of magic states** whose locations have
gadgets in the table `MFGad.mfGadT`. -/
structure LvlT (Out : Type) [Fintype Out] [DecidableEq Out] where
  /-- The wires. -/
  W : Type
  /-- The wires are finitely many. -/
  [instF : Fintype W]
  /-- Equality of wires is decidable. -/
  [instD : DecidableEq W]
  /-- The number of locations, minus two. -/
  n : ℕ
  /-- The circuit. -/
  Ws : WSpec W n Out
  /-- Every location has a gadget. -/
  hdom : ∀ j, Ws.kind j ∈ mfDomT Ws.bit

attribute [instance] LvlT.instF LvlT.instD

open Classical in
/-- **The preparations of magic states** among the locations of a circuit. -/
noncomputable def LvlT.isT (L : LvlT Out) (j : Fin (L.n + 2)) : Bool :=
  decide (L.Ws.kind j ∈ (tFr : Set (WLoc L.W)))

end MFGad

end HilbertMB
