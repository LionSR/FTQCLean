/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Compile

/-!
# Qubits moving on a lattice during a CSS circuit

A schedule of a CSS circuit assigns to every location a direction (that of a move, or that from the
control of a `CNOT` to its target; none for the other locations), a time step and the position of
its first qubit on the lattice `ℤ × ℤ`. A wait location with a direction is a move by one unit. A
preparation with a direction is a place where a state arrives from outside the circuit. The walk of
the qubits along a scheduled program (`CSSTower.Walk`) checks that every qubit has a location in
every time step between its preparation and its measurement, at the position where the previous
location has left it, and that a measured qubit is not used again. This file defines the walk,
checks it in the kernel for the gadgets of the placed simulation of the `[[7, 1, 3]]` code
(`AGP.Grid.ec_walk`, `AGP.Grid.go_walk`, `AGP.Grid.cnot_walk`, `AGP.Grid.prep_walk`,
`AGP.Grid.meas_walk`), and moves the result to the places of the gadgets in a circuit
(`AGP.Grid.walk_place`).

## Main definitions

* `CSSTower.Sch`, `CSSTower.QSt`: the schedule of a location; the state of a qubit on the lattice.
* `CSSTower.WPre`, `CSSTower.wpost`, `CSSTower.Walk`, `CSSTower.wend`: the walk of the qubits.
* `AGP.Grid.lwalk`: the walk of the qubits of a gadget, computed on lists.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090, Section 3; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

namespace CSSTower

/-- **The schedule of a location**: its direction, its time step and the position of its first
qubit. -/
abbrev Sch : Type := Option (Fin 4) × ℕ × ℤ × ℤ

/-- **The state of a qubit on the lattice**: `none` before its preparation, `some none` after its
measurement, and in between the time step and the position of its next location. -/
abbrev QSt : Type := Option (Option (ℕ × ℤ × ℤ))

/-- A qubit whose next location is at the time step `t` and the position `p`. -/
abbrev live (t : ℕ) (p : ℤ × ℤ) : QSt := some (some (t, p))

open AGP.Grid (unit)

section Walk

variable {Q L : Type} [DecidableEq Q]

omit [DecidableEq Q] in
/-- **The condition on a location**: its qubits are where the schedule puts it. -/
def WPre (σ : Sch) (s : Q → QSt) : Op Q → Prop
  | .prep q => s q = none
  | .wait q => s q = live σ.2.1 σ.2.2
  | .meas q => σ.1 = none ∧ s q = live σ.2.1 σ.2.2
  | .cnot a c _ => σ.1 ≠ none ∧ s a = live σ.2.1 σ.2.2 ∧ s c = live σ.2.1 (σ.2.2 + unit σ.1)

/-- **The states of the qubits after a location.** -/
def wpost (σ : Sch) (s : Q → QSt) : Op Q → Q → QSt
  | .prep q => Function.update s q (live (σ.2.1 + 1) σ.2.2)
  | .wait q => Function.update s q (live (σ.2.1 + 1) (σ.2.2 + unit σ.1))
  | .meas q => Function.update s q (some none)
  | .cnot a c _ => Function.update (Function.update s a (live (σ.2.1 + 1) σ.2.2)) c
      (live (σ.2.1 + 1) (σ.2.2 + unit σ.1))

/-- **The walk of the qubits along a scheduled program** (Gottesman, Definition 10.1): every
location finds its qubits at its time step and at its position. -/
def Walk (σ : L → Sch) : (Q → QSt) → List (L × Op Q) → Prop
  | _, [] => True
  | s, x :: P => WPre (σ x.1) s x.2 ∧ Walk σ (wpost (σ x.1) s x.2) P

/-- The states of the qubits after a scheduled program. -/
def wend (σ : L → Sch) (s : Q → QSt) (P : List (L × Op Q)) : Q → QSt :=
  P.foldl (fun s x => wpost (σ x.1) s x.2) s

@[simp]
theorem wend_nil (σ : L → Sch) (s : Q → QSt) : wend σ s [] = s := rfl

@[simp]
theorem wend_cons (σ : L → Sch) (s : Q → QSt) (x : L × Op Q) (P : List (L × Op Q)) :
    wend σ s (x :: P) = wend σ (wpost (σ x.1) s x.2) P := rfl

theorem wend_append (σ : L → Sch) (s : Q → QSt) (P P' : List (L × Op Q)) :
    wend σ s (P ++ P') = wend σ (wend σ s P) P' :=
  List.foldl_append

theorem walk_append {σ : L → Sch} {s : Q → QSt} {P P' : List (L × Op Q)} :
    Walk σ s (P ++ P') ↔ Walk σ s P ∧ Walk σ (wend σ s P) P' := by
  induction P generalizing s with
  | nil => simp [Walk]
  | cons x P ih => simp only [List.cons_append, Walk, wend_cons, ih, and_assoc]

/-- A location changes the states of its qubits only. -/
theorem wpost_of_notMem {σ : Sch} {s : Q → QSt} {op : Op Q} {q : Q} (h : q ∉ op.supp) :
    wpost σ s op q = s q := by
  cases op <;> simp_all [wpost, Op.supp]

end Walk

end CSSTower

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost)

/-! ### The walk of the qubits of a gadget -/

/-- The schedule of a placed location. -/
def esch (e : Ent) : Sch := e.2.2

/-- The states of the qubits of a gadget after a location, if they are where it needs them. -/
def lstep (e : Ent) (s : List QSt) : Option (List QSt) :=
  let d := e.2.2.1
  let t := e.2.2.2.1
  let p := e.2.2.2.2
  match e.1 with
  | .prep0 q | .prepP q =>
    if q < s.length ∧ s.getD q none = none then some (s.set q (live (t + 1) p)) else none
  | .restG q | .restM q =>
    if s.getD q none = live t p then some (s.set q (live (t + 1) (p + unit d))) else none
  | .measZ q | .measX q =>
    if d = none ∧ s.getD q none = live t p then some (s.set q (some none)) else none
  | .cnot c a =>
    if d ≠ none ∧ c ≠ a ∧ s.getD c none = live t p ∧ s.getD a none = live t (p + unit d) then
      some ((s.set c (live (t + 1) p)).set a (live (t + 1) (p + unit d))) else none

/-- **The walk of the qubits of a gadget**: their states after its locations. -/
def lwalk : List Ent → List QSt → Option (List QSt)
  | [], s => some s
  | e :: l, s => match lstep e s with
    | some s' => lwalk l s'
    | none => none

/-- Seven qubits in a row from the position `p` on, with the time step `t`. -/
def row7 (t : ℕ) (p : ℤ × ℤ) (y : ℤ) : List QSt :=
  (List.range 7).map fun j : ℕ => live t (p + ((j : ℤ), y))

instance : DecidableEq (Option (List QSt)) :=
  letI : DecidableEq (List QSt) := inferInstance
  inferInstance

/-- `n` qubits in the state `x`. -/
def qs (n : ℕ) (x : QSt) : List QSt := List.replicate n x

/-- **The walk of the EC gadget**: it takes the data from their row at the coupling to the ancilla
`|+̄⟩` to the row at the first time step of the next location. -/
theorem ec_walk : ∀ tw : Bool, lwalk (ecL tw) (row7 (tA tw) 0 (rowX tw) ++ qs 14 none) =
    some (row7 (period tw) 0 (rowD tw) ++ qs 14 (some none)) := by
  decide +kernel

/-- **The walk of a block without partner.** -/
theorem go_walk : ∀ tw u : Bool, ∀ d : Option (Fin 4),
    lwalk (goL tw d u) (row7 0 0 (rowD tw)) = some (row7 (tA tw) (cellOff tw d) (rowX tw)) := by
  decide +kernel

/-- **The walk of the two blocks of a `CNOT`.** -/
theorem cnot_walk : ∀ tw u : Bool, ∀ d : Fin 4,
    lwalk (cnotL tw d u) (row7 0 0 (rowD tw) ++ row7 0 (cellOff tw (some d)) (rowD tw)) =
      some (row7 (tA tw) 0 (rowX tw) ++ row7 (tA tw) (cellOff tw (some d)) (rowX tw)) := by
  decide +kernel

theorem prep_walk : ∀ tw b : Bool, ∀ d : Option (Fin 4),
    lwalk (prepG tw b d) (qs 7 none) = some (row7 (tA tw) 0 (rowX tw)) := by
  decide +kernel

theorem meas_walk : ∀ tw b : Bool,
    lwalk (measL tw b) (row7 0 0 (rowD tw)) = some (qs 7 (some none)) := by
  decide +kernel

end Grid

end AGP
