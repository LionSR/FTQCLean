/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.PlanarFaults

/-!
# The lines of the matching graph of the planar surface code

The matching graph of Fowler (`1206.0800`, Fig. 4) has a vertex for every possible detection
event `(r, c, t)` of the `Z`-check `(r, c)`, and a *line* for every pair of detection events that a
single error can cause. The columns are shifted by one here: the vertices are `(r, c, t)` with
`0 ≤ c ≤ C + 1`, the `Z`-check `(r, c)` has column `c + 1`, and the columns `0` and `C + 1` are the
left and the right boundary, where an error triggers no detection event.

There are six kinds of lines, with displacements

* `Line.h`: `(0, 1, 0)`, errors on horizontal data qubits;
* `Line.v`: `(1, 0, 0)`, errors on vertical data qubits;
* `Line.s`: `(0, 0, 1)`, errors on ancillas of `Z`-checks and wrong outcomes;
* `Line.hs`: `(0, 1, 1)` and `Line.vs`: `(1, 0, 1)`, errors on a data qubit between its two
  interactions with `Z`-checks;
* `Line.ds`: `(1, -1, 1)`, errors on an ancilla of an `X`-check that are copied to its eastern and
  southern data qubits.

Every single error is assigned to one line, or to none if it triggers no detection event. An error
that triggers one detection event next to the boundary can be assigned to several lines with the
same effect; the assignment below avoids that these errors add up on one line.

## Main definitions

* `PlanarCode.Line`, `PlanarCode.ends`: the lines and their end vertices.
* `PlanarCode.Gate.line`, `PlanarCode.Rest.line`, `PlanarCode.Fault.line`: the line of an error.

## Main results

* `PlanarCode.sym2_ends_injective`: a line is determined by its end vertices.
-/

namespace PlanarCode

variable {m C T : ℕ}

/-- The vertices `(r, c, t)` of the matching graph: row, column (shifted by one, with the boundary
columns `0` and `C + 1`) and time of a detection event. -/
abbrev Vertex (m C T : ℕ) : Type := Fin (m + 1) × Fin (C + 2) × Fin (T + 1)

/-- The lines of the matching graph, each given by its first vertex or by the data qubit that
causes it. -/
inductive Line (m C T : ℕ) : Type
  /-- The line from `(r, c, t)` to `(r, c + 1, t)`. -/
  | h (r : Fin (m + 1)) (c : Fin (C + 1)) (t : Fin (T + 1))
  /-- The line from `(r, c + 1, t)` to `(r + 1, c + 1, t)`. -/
  | v (r : Fin m) (c : Fin C) (t : Fin (T + 1))
  /-- The line from `(r, c + 1, t)` to `(r, c + 1, t + 1)`. -/
  | s (r : Fin (m + 1)) (c : Fin C) (t : Fin T)
  /-- The line from `(r, c, t)` to `(r, c + 1, t + 1)`. -/
  | hs (r : Fin (m + 1)) (c : Fin (C + 1)) (t : Fin T)
  /-- The line from `(r, c + 1, t)` to `(r + 1, c + 1, t + 1)`. -/
  | vs (r : Fin m) (c : Fin C) (t : Fin T)
  /-- The line from `(r, c + 1, t)` to `(r + 1, c, t + 1)`. -/
  | ds (r : Fin m) (c : Fin (C + 1)) (t : Fin T)
  deriving DecidableEq

/-- The two end vertices of a line. -/
def ends : Line m C T → Vertex m C T × Vertex m C T
  | .h r c t => ((r, c.castSucc, t), (r, c.succ, t))
  | .v r c t => ((r.castSucc, c.castSucc.succ, t), (r.succ, c.castSucc.succ, t))
  | .s r c t => ((r, c.castSucc.succ, t.castSucc), (r, c.castSucc.succ, t.succ))
  | .hs r c t => ((r, c.castSucc, t.castSucc), (r, c.succ, t.succ))
  | .vs r c t => ((r.castSucc, c.castSucc.succ, t.castSucc), (r.succ, c.castSucc.succ, t.succ))
  | .ds r c t => ((r.castSucc, c.succ, t.castSucc), (r.succ, c.castSucc, t.succ))

/-- A line is determined by its set of end vertices. -/
theorem sym2_ends_injective :
    Function.Injective fun e : Line m C T => s((ends e).1, (ends e).2) := by
  intro e e' h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases e <;> cases e' <;>
    simp only [ends, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2 <;>
    first
    | omega
    | (simp only [Line.h.injEq, Line.v.injEq, Line.s.injEq, Line.hs.injEq, Line.vs.injEq,
        Line.ds.injEq, Fin.ext_iff]; omega)

noncomputable instance : Fintype (Line m C T) :=
  Fintype.ofInjective _ sym2_ends_injective

/-- Whether an optional Pauli error has an `X` part. -/
def hasX : Option SinglePauliType → Bool
  | none => false
  | some .X => true
  | some .Z => false
  | some .Y => true

/-- The line of an error after the gate `g` in round `r`, depending on whether the error has an `X`
part on the ancilla and on the data qubit of the gate (Fowler `1206.0800`, Fig. 3). -/
def Gate.line (r : Fin T) : Gate m C → Bool → Bool → Option (Line m C T)
  | _, false, false => none
  | .xN i c, true, false => some (.h i.castSucc c r.castSucc)
  | .xN i c, false, true => some (.h i.castSucc c r.castSucc)
  | .xN _ _, true, true => none
  | .xW i c, true, false => some (.ds i c.succ r)
  | .xW i c, false, true => some (.vs i c r)
  | .xW i c, true, true => some (.h i.castSucc c.succ r.castSucc)
  | .xE i c, true, false => some (.h i.succ c.castSucc r.succ)
  | .xE i c, false, true => some (.vs i c r)
  | .xE i c, true, true => some (.ds i c.castSucc r)
  | .xS _ _, true, false => none
  | .xS i c, false, true => some (.h i.succ c r.succ)
  | .xS i c, true, true => some (.h i.succ c r.succ)
  | .zN i c, true, false => some (.s i.succ c r)
  | .zN i c, false, true => some (.vs i c r)
  | .zN i c, true, true => some (.v i c r.castSucc)
  | .zW i c, true, false => some (.s i c r)
  | .zW i c, false, true => some (.hs i c.castSucc r)
  | .zW i c, true, true => some (.h i c.castSucc r.castSucc)
  | .zE i c, true, false => some (.s i c r)
  | .zE i c, false, true => some (.h i c.succ r.succ)
  | .zE i c, true, true => some (.hs i c.succ r)
  | .zS i c, true, false => some (.s i.castSucc c r)
  | .zS i c, false, true => some (.v i c r.succ)
  | .zS i c, true, true => some (.vs i c r)

/-- The line of an error with an `X` part on a boundary qubit that rests in a `CNOT` layer of round
`r`. -/
def Rest.line (r : Fin T) : Rest m C → Line m C T
  | .xW i => .ds i 0 r
  | .xE i => .ds i (Fin.last C) r
  | .zN c => .s 0 c r
  | .zS c => .s (Fin.last m) c r
  | .dN c => .h (Fin.last m) c r.castSucc
  | .dW i => .hs i (Fin.last C) r
  | .dE i => .hs i 0 r
  | .dS c => .h 0 c r.succ

/-- The line of an `X` error on a data qubit at the time of a detection layer. -/
def dataLine (t : Fin (T + 1)) : Data m C → Line m C T
  | Sum.inl (i, c) => .h i c t
  | Sum.inr (i, c) => .v i c t

/-- The line of an `X` error on an ancilla before the first or after the last `CNOT` layer. -/
def ancLine (r : Fin T) : Anc m C → Option (Line m C T)
  | Sum.inl _ => none
  | Sum.inr (i, c) => some (.s i c r)

/-- **The line of a single error**, or none if the error triggers no detection event and does not
flip the logical readout. -/
def Fault.line {cyc : Cycle} : Fault cyc m C T → Option (Line m C T)
  | .idle r _ q τ => if hasX (some τ) then some (dataLine r.castSucc q) else none
  | .prep r _ a => ancLine r a
  | .before r _ a τ => if hasX (some τ) then ancLine r a else none
  | .cnot r g τ => g.line r (hasX τ.val.1) (hasX τ.val.2)
  | .rest r ρ τ => if hasX (some τ) then some (ρ.line r) else none
  | .after r _ a τ => if hasX (some τ) then ancLine r a else none
  | .outcome r a => ancLine r a
  | .final q => some (dataLine (Fin.last T) q)

end PlanarCode
