/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# The wires of a circuit with selected attempts

A location of a circuit with selected attempts (`CSSTower.SelectCircuit`) puts out one wire for
each of its qubits: the wire `(l, false)` on its first qubit and `(l, true)` on its second one. At
fixed choices every qubit holds, at every time, the wire put out by the last location that acted on
it, or the wire moved to it by a choice (`CSSTower.SelectCircuit.wires`). Which of the attempts
fills a slot depends on the choices, but the next use of a wire, if it is used, does not: the wires
of all attempts at one block enter the same location. A circuit is *once used*
(`CSSTower.SelectCircuit.OnceUsed`) when every wire has one place where it can be used, whatever
the choices are.

## Main definitions

* `CSSTower.Op.port`, `CSSTower.Op.qubit`: the position of a qubit in a location.
* `CSSTower.SelectCircuit.wireStep`, `CSSTower.SelectCircuit.wires`: the wires held by the qubits.
* `CSSTower.SelectCircuit.UsesTo`, `CSSTower.SelectCircuit.OnceUsed`: every wire has one place of
  use.

## Main statements

* `CSSTower.SelectCircuit.usesTo_append`: the uses along a program, part by part.
* `CSSTower.SelectCircuit.record_congr_of_prefix`: the records of the first locations depend only on
  their faults and tape.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 14.2, 14.3.
-/

namespace CSSTower

/-- **The locations before a label**: in a program with distinct labels they are the ones before the
location with this label. -/
theorem takeWhile_split {L α : Type} [DecidableEq L] {pre rest : List (L × α)} {x : L × α}
    (h : ((pre ++ x :: rest).map Prod.fst).Nodup) :
    (pre ++ x :: rest).takeWhile (fun y => decide (y.1 ≠ x.1)) = pre ∧
      (pre ++ x :: rest).dropWhile (fun y => decide (y.1 ≠ x.1)) = x :: rest := by
  induction pre with
  | nil => simp
  | cons y pre ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at h
    have hy : y.1 ≠ x.1 := fun he => h.1 (List.mem_map.mpr ⟨x, by simp, he.symm⟩)
    obtain ⟨h1, h2⟩ := ih h.2
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, hy, ne_eq,
      not_false_eq_true, decide_true, ite_true] at h1 h2 ⊢
    exact ⟨by rw [h1], h2⟩

namespace Op

variable {Q : Type}

/-- The qubit of a location at a position: the second qubit of a `CNOT` at `true`, else the first
one. -/
def qubit : Op Q → Bool → Q
  | prep q, _ => q
  | cnot a b _, j => bif j then b else a
  | meas q, _ => q
  | wait q, _ => q

/-- **The position of a qubit in a location**: `false` for the first qubit, `true` for the second
one. -/
def port [DecidableEq Q] : Op Q → Q → Option Bool
  | prep a, q => if q = a then some false else none
  | cnot a b _, q => if q = a then some false else if q = b then some true else none
  | meas a, q => if q = a then some false else none
  | wait a, q => if q = a then some false else none

variable [DecidableEq Q]

theorem qubit_of_port {op : Op Q} {q : Q} {j : Bool} (h : op.port q = some j) :
    op.qubit j = q := by
  cases op with
  | cnot a b hab =>
    simp only [port] at h
    split_ifs at h with h1 h2
    · rw [h1, ← Option.some.inj h]
      rfl
    · rw [h2, ← Option.some.inj h]
      rfl
  | _ =>
    simp only [port] at h
    split_ifs at h with h1
    rw [h1]
    rfl

theorem port_eq_none {op : Op Q} {q : Q} : op.port q = none ↔ q ∉ op.supp := by
  cases op with
  | cnot a b hab =>
    simp only [port]
    split_ifs with h1 h2 <;> simp [supp, *]
  | _ =>
    simp only [port]
    split_ifs with h1 <;> simp [supp, *]

theorem port_map {Q' : Type} [DecidableEq Q'] (ι : Q → Q') (hι : Function.Injective ι) (op : Op Q)
    (q : Q) : (op.map ι hι).port (ι q) = op.port q := by
  cases op <;> simp [map, port, hι.eq_iff]

end Op

namespace Select

/-- A move writes into a qubit the source of one of its slots, or keeps it. -/
theorem moveV_cases {Q α : Type} [DecidableEq Q] (ps : List (Q × Q)) (src v : Q → α) (q : Q) :
    moveV ps src v q = v q ∨ ∃ b, (q, b) ∈ ps ∧ moveV ps src v q = src b := by
  induction ps generalizing v with
  | nil => exact Or.inl rfl
  | cons x ps ih =>
    rw [moveV_cons]
    rcases ih (Function.update v x.1 (src x.2)) with h | ⟨b, hb, h⟩
    · by_cases hq : q = x.1
      · refine Or.inr ⟨x.2, by rw [hq]; exact List.mem_cons_self, ?_⟩
        rw [h, hq, Function.update_self]
      · exact Or.inl (by rw [h, Function.update_of_ne hq])
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- Moves of mapped values are mapped moves. -/
theorem moveV_comp {Q α β : Type} [DecidableEq Q] (f : α → β) (ps : List (Q × Q))
    (src v : Q → α) (q : Q) :
    moveV ps (fun q => f (src q)) (fun q => f (v q)) q = f (moveV ps src v q) := by
  induction ps generalizing v with
  | nil => rfl
  | cons x ps ih =>
    rw [moveV_cons, moveV_cons, ← ih]
    refine congrArg (fun u => moveV ps _ u q) (funext fun q' => ?_)
    by_cases hq : q' = x.1
    · rw [hq, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]

end Select

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- **The move of a fixed choice**, for any values of the qubits. -/
def moveOf {α : Type} (c : Choice C.Q C.L) (h : C.Q → α) (g : Select C.Q C.L) : C.Q → α :=
  Select.moveV (g.slot.zip (g.blk (c g))) h h

/-- The wires after one location and the moves of the choices after it. -/
def wireStep (c : Choice C.Q C.L) (h : C.Q → Option (C.L × Bool)) (x : C.L × Op C.Q) :
    C.Q → Option (C.L × Bool) :=
  (C.sel x.1).foldl (C.moveOf c) fun q => ((x.2.port q).map (Prod.mk x.1)).or (h q)

/-- **The wires held by the qubits** after the locations of a list, from the wires `h`. -/
def wires (c : Choice C.Q C.L) (P : List (C.L × Op C.Q)) (h : C.Q → Option (C.L × Bool)) :
    C.Q → Option (C.L × Bool) :=
  P.foldl (C.wireStep c) h

/-- **The uses of the wires** along a list of locations are the ones named by `cons`: a wire that
enters the location `l` at the position `j` has `cons w = inl (l, j)`. -/
def UsesTo {κ : Type} (c : Choice C.Q C.L) (cons : C.L × Bool → (C.L × Bool) ⊕ κ) :
    List (C.L × Op C.Q) → (C.Q → Option (C.L × Bool)) → Prop
  | [], _ => True
  | x :: P, h => (∀ q j w, x.2.port q = some j → h q = some w → cons w = Sum.inl (x.1, j)) ∧
      UsesTo c cons P (C.wireStep c h x)

/-- **Every wire has one place of use**, whatever the choices are: one position of one location, or
one of the output qubits `out`. -/
def OnceUsed {κ : Type} (out : κ → C.Q) : Prop :=
  ∃ cons : C.L × Bool → (C.L × Bool) ⊕ κ, ∀ c : Choice C.Q C.L,
    C.UsesTo c cons C.prog (fun _ => none) ∧
      ∀ x w, C.wires c C.prog (fun _ => none) (out x) = some w → cons w = Sum.inr x

theorem wires_append (c : Choice C.Q C.L) (P P' : List (C.L × Op C.Q))
    (h : C.Q → Option (C.L × Bool)) : C.wires c (P ++ P') h = C.wires c P' (C.wires c P h) := by
  simp only [wires, List.foldl_append]

theorem usesTo_append {κ : Type} {c : Choice C.Q C.L} {cons : C.L × Bool → (C.L × Bool) ⊕ κ}
    {P P' : List (C.L × Op C.Q)} {h : C.Q → Option (C.L × Bool)} :
    C.UsesTo c cons (P ++ P') h ↔ C.UsesTo c cons P h ∧ C.UsesTo c cons P' (C.wires c P h) := by
  induction P generalizing h with
  | nil => simp [UsesTo, wires]
  | cons x P ih =>
    rw [List.cons_append, UsesTo, UsesTo, ih, and_assoc]
    rfl

/-- **The use of a wire** at a location of a program. -/
theorem UsesTo.at {κ : Type} {c : Choice C.Q C.L} {cons : C.L × Bool → (C.L × Bool) ⊕ κ}
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} {h : C.Q → Option (C.L × Bool)}
    (hu : C.UsesTo c cons (pre ++ x :: rest) h) {q : C.Q} {j : Bool} {w : C.L × Bool}
    (hj : x.2.port q = some j) (hw : C.wires c pre h q = some w) : cons w = Sum.inl (x.1, j) :=
  (C.usesTo_append.mp hu).2.1 q j w hj hw

/-- **The records of the first locations of a program** depend only on the faults and the tape of
these locations. -/
theorem record_congr_of_prefix {pre rest : List (C.L × Op C.Q)} (h : C.prog = pre ++ rest)
    {F F' : C.L → Fault} {ω ω' : C.L → Bool} (hF : ∀ x ∈ pre, F x.1 = F' x.1)
    (hω : ∀ x ∈ pre, ω x.1 = ω' x.1) {l : C.L} (hl : l ∈ pre.map Prod.fst) :
    C.record F ω l = C.record F' ω' l := by
  have hr : l ∉ rest.map Prod.fst := fun hr => by
    have hnd := C.nodup
    rw [h, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 l hl l hr rfl
  have hp : pre.foldl (C.stepBoth F ω) (0, 0) = pre.foldl (C.stepBoth F' ω') (0, 0) :=
    List.foldl_ext _ _ _ fun st x hx => by
      unfold stepBoth stepPair
      rw [hF x hx, hω x hx]
  rw [record, record, run, run, h, List.foldl_append, List.foldl_append,
    recOf_foldl_stepBoth_of_notMem C F ω rest _ hr,
    recOf_foldl_stepBoth_of_notMem C F' ω' rest _ hr, hp]

end SelectCircuit

end CSSTower
