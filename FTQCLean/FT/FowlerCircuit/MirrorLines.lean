/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.MirrorRecords
import FTQCLean.FT.FowlerCircuit.PlanarLines

/-!
# The matching graph of the `X`-checks

The syndrome extraction circuit of the planar surface code (Fowler `1206.0800`, Fig. 2) also detects
`Z` errors, by the `X`-checks. Their matching graph has the same six kinds of lines as that of the
`Z`-checks, but the lines have other error rates, because all checks interact with their data qubits
in the same order.

The code is transposed here, so that the logical operator of `Z` errors runs from left to right: the
`X`-check `(i, c)` at time `t` has the vertex in row `c` and column `i + 1`, and the columns `0` and
`m + 1` are the boundary. In these coordinates the last kind of lines has the displacement
`(-1, 1, 1)` instead of `(1, -1, 1)`.

The experiment ends with the measurement of `X` on every data qubit. All errors are the ones of
`PlanarFaults.lean`, except that a wrong outcome of the final measurement is now a `Z` error.

## Main definitions

* `PlanarCode.endsX`: the end vertices of the lines of the matching graph of the `X`-checks.
* `PlanarCode.Gate.lineX`, `PlanarCode.Rest.lineX`, `PlanarCode.Fault.lineX`: the line of an error.
* `PlanarCode.Fault.pauliX`, `PlanarCode.faultModelX`: the errors as Pauli operators in the circuit
  with the final measurement of `X`.
* `PlanarCode.detectorsX`: the detection events of the `X`-checks and the logical `X` readout.
-/

open FlatCircuit

namespace PlanarCode

variable {m C T : ℕ}

/-- The two end vertices of a line of the matching graph of the `X`-checks. The lines `ds r c t` run
from `(r + 1, c, t)` to `(r, c + 1, t + 1)`; the others are those of `ends`. -/
def endsX : Line m C T → Vertex m C T × Vertex m C T
  | .ds r c t => ((r.succ, c.castSucc, t.castSucc), (r.castSucc, c.succ, t.succ))
  | .h r c t => ends (.h r c t)
  | .v r c t => ends (.v r c t)
  | .s r c t => ends (.s r c t)
  | .hs r c t => ends (.hs r c t)
  | .vs r c t => ends (.vs r c t)

/-- Whether an optional Pauli error has a `Z` part. -/
def hasZ : Option SinglePauliType → Bool
  | none => false
  | some .X => false
  | some .Z => true
  | some .Y => true

/-- The line of an error after the gate `g` in round `r` in the matching graph of the `X`-checks,
depending on whether the error has a `Z` part on the ancilla and on the data qubit of the gate. -/
def Gate.lineX (r : Fin T) : Gate m C → Bool → Bool → Option (Line C m T)
  | _, false, false => none
  | .xN i c, true, false => some (.s c i r)
  | .xN i c, false, true => some (.hs c i.castSucc r)
  | .xN i c, true, true => some (.h c i.castSucc r.castSucc)
  | .xW i c, true, false => some (.s c.succ i r)
  | .xW i c, false, true => some (.vs c i r)
  | .xW i c, true, true => some (.v c i r.castSucc)
  | .xE i c, true, false => some (.s c.castSucc i r)
  | .xE i c, false, true => some (.v c i r.succ)
  | .xE i c, true, true => some (.vs c i r)
  | .xS i c, true, false => some (.s c i r)
  | .xS i c, false, true => some (.h c i.succ r.succ)
  | .xS i c, true, true => some (.hs c i.succ r)
  | .zN i c, true, false => some (.v c i r.castSucc)
  | .zN i c, false, true => some (.v c i r.castSucc)
  | .zN _ _, true, true => none
  | .zW i c, true, false => some (.ds c i r)
  | .zW i c, false, true => some (.hs c.castSucc i r)
  | .zW i c, true, true => Fin.cases none (fun j => some (.v c j r.castSucc)) i
  | .zE i c, true, false => Fin.lastCases none (fun j => some (.v c j r.succ)) i
  | .zE i c, false, true => some (.hs c.succ i r)
  | .zE i c, true, true => some (.ds c i r)
  | .zS _ _, true, false => none
  | .zS i c, false, true => some (.v c i r.succ)
  | .zS i c, true, true => some (.v c i r.succ)

/-- The line of an error with a `Z` part on a boundary qubit that rests in a `CNOT` layer of round
`r`, or none if the error has no effect. -/
def Rest.lineX (r : Fin T) : Rest m C → Option (Line C m T)
  | .xW i => some (.s 0 i r)
  | .xE i => some (.s (Fin.last C) i r)
  | .zN _ => none
  | .zS _ => none
  | .dN c => some (.hs c (Fin.last m) r)
  | .dW i => some (.hs (Fin.last C) i r)
  | .dE i => some (.hs 0 i r)
  | .dS c => some (.h c 0 r.succ)

/-- The line of a `Z` error on a data qubit at the time of a detection layer. -/
def dataLineX (t : Fin (T + 1)) : Data m C → Line C m T
  | Sum.inl (i, c) => .h c i t
  | Sum.inr (i, c) => .v c i t

/-- The line of a `Z` error on an ancilla before the first or after the last `CNOT` layer. -/
def ancLineX (r : Fin T) : Anc m C → Option (Line C m T)
  | Sum.inl (i, c) => some (.s c i r)
  | Sum.inr _ => none

/-- **The line of a single error in the matching graph of the `X`-checks**, or none if the error
triggers no detection event of an `X`-check and does not flip the logical `X` readout. -/
def Fault.lineX {cyc : Cycle} : Fault cyc m C T → Option (Line C m T)
  | .idle r _ q τ => if hasZ (some τ) then some (dataLineX r.castSucc q) else none
  | .prep r _ a => ancLineX r a
  | .before r _ a τ => if hasZ (some τ) then ancLineX r a else none
  | .cnot r g τ => g.lineX r (hasZ τ.val.1) (hasZ τ.val.2)
  | .rest r ρ τ => if hasZ (some τ) then ρ.lineX r else none
  | .after r _ a τ => if hasZ (some τ) then ancLineX r a else none
  | .outcome r a => ancLineX r a
  | .final q => some (dataLineX (Fin.last T) q)

/-! ### The circuit and its errors -/

/-- The Pauli operator of an error if the data qubits are measured in the basis of `X`: a wrong
outcome of the final measurement is a `Z` error, and all other errors are the same as before. -/
def Fault.pauliX {cyc : Cycle} : Fault cyc m C T → Pauli (Qubit m C T)
  | .final q => SinglePauliType.Z.toPauli (Sum.inl q)
  | .idle r i q τ => (Fault.idle r i q τ : Fault cyc m C T).pauli
  | .prep r i a => (Fault.prep r i a : Fault cyc m C T).pauli
  | .before r i a τ => (Fault.before r i a τ : Fault cyc m C T).pauli
  | .cnot r g τ => (Fault.cnot r g τ : Fault cyc m C T).pauli
  | .rest r ρ τ => (Fault.rest r ρ τ : Fault cyc m C T).pauli
  | .after r i a τ => (Fault.after r i a τ : Fault cyc m C T).pauli
  | .outcome r a => (Fault.outcome r a : Fault cyc m C T).pauli

variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

/-- The circuit for the logical `X` operator: `T` rounds of parallel syndrome extraction followed by
the measurement of `X` on all data qubits. -/
abbrev circuitX : FlatCircuit (Qubit m C T) := (sched m C).circX O

/-- The fault model of this circuit: every single error as a Pauli operator at its step. -/
noncomputable def faultModelX (cyc : Cycle) : FaultModel (circuitX O) where
  Mech := Fault cyc m C T
  step μ := (sched m C).layerFinX O μ.layer
  pauli := Fault.pauliX
  roFlip _ := 0

/-- The logical `X` operator on the first row of horizontal data qubits. -/
def firstRow : Data m C → F2
  | Sum.inl (i, _) => if i.val = 0 then 1 else 0
  | Sum.inr _ => 0

/-- The detection events `(t, a)` of the `X`-checks, for `0 ≤ t ≤ T`, and the logical readout, the
parity of the final `X` readouts of the first row. -/
noncomputable def detectorsX :
    DetectorData (circuitX O) (Fin (T + 1) × XCheck m C) Unit where
  det := Matrix.of fun d => (sched m C).eventRowX O d.1 d.2
  obs := Matrix.of fun _ => (sched m C).readoutRowX O firstRow

end PlanarCode
