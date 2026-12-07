/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Basic

/-!
# Kinds of locations

A circuit is drawn on a grid of qubits and time steps; a *location* is a place of the circuit
where a fault can occur. There are four kinds of location: the preparation of a qubit, a gate,
a qubit waiting for one time step, and a measurement. Classical computation is not a location:
it is assumed perfect.

The fault-tolerance layer never fixes the type of locations of a circuit: a circuit comes with
a finite type `Loc` of its own, and a function `Loc → LocKind` where the kinds matter (noise
models whose rates depend on the kind, the counting of locations of an extended rectangle).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1.

## Main definitions

* `LocKind`: the four kinds of location.
-/

/-- The kinds of location of a circuit (Gottesman, Definition 10.1, p. 160). -/
inductive LocKind
  /-- The preparation of a qubit in a fixed state. -/
  | prep
  /-- A gate. -/
  | gate
  /-- A qubit that waits for one time step. -/
  | wait
  /-- A measurement. -/
  | meas
  deriving DecidableEq, Repr

instance : Fintype LocKind where
  elems := {.prep, .gate, .wait, .meas}
  complete := by
    intro k
    cases k <;> simp
