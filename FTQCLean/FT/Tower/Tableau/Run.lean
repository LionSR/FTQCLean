/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Signed
import FTQCLean.Clifford.Circuit

/-!
# The tableau run of a list of instructions

The Gottesman–Knill update of a list of signed Pauli operators fixing a state, through a list
of instructions with their locations (Gottesman, Procedure 6.4, Section 6.2.3):

* a Clifford gate `g` conjugates every operator: `p ↦ g p g†` (`CliffordGate.apply`), with the
  same sign mask;
* a measurement of a Pauli operator `M` at the location `l` keeps the operators commuting with
  `M`; if some operator `g` anticommutes with `M`, every other anticommuting operator `e` is
  replaced by `e g` (which commutes with `M`) and `g` is dropped; finally `M` with the sign
  mask of `l` is added (after the measurement the state is fixed by `(-1)^{τ l} M`).

When no operator anticommutes with `M`, the outcome is determined by the operators of the list up
to the signs: `M` (or `-M`) is a product of operators of the list, and the product of these with
the new operator is a detector (`Tableau.SPauli.Fixes.eq_zero_of_detector`).

## Main definitions

* `FTQCLean.Tower.Tableau.anti`: anticommutation test.
* `FTQCLean.Tower.Tableau.measStep`, `FTQCLean.Tower.Tableau.stepI`,
  `FTQCLean.Tower.Tableau.run`.
-/

open Finset Matrix

namespace FTQCLean.Tower.Tableau

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- Whether `p` anticommutes with `M`. -/
def anti (M p : Pauli Q) : Bool := decide (Symp.form p.toSymp M.toSymp ≠ 0)

/-- The update of a measurement of `M` at the location `l`. -/
def measStep (M : Pauli Q) (l : L) (S : List (SPauli Q L)) : List (SPauli Q L) :=
  match S.find? (fun e => anti M e.p) with
  | none => S ++ [⟨M, Pi.single l 1⟩]
  | some g => S.filter (fun e => !anti M e.p) ++
      (S.filter (fun e => anti M e.p)).map (fun e => e.mul g) ++ [⟨M, Pi.single l 1⟩]

/-- The update of one instruction at the location `l`. -/
def stepI : CircuitInstr Q → L → List (SPauli Q L) → List (SPauli Q L)
  | .gate g, _, S => S.map fun e => ⟨g.apply e.p, e.r⟩
  | .mpp M, l, S => measStep M l S

/-- **The tableau run** of a list of instructions with their locations, the first instruction
first. -/
def run (ls : List (CircuitInstr Q × L)) (S : List (SPauli Q L)) : List (SPauli Q L) :=
  ls.foldl (fun S il => stepI il.1 il.2 S) S

@[simp] theorem run_nil (S : List (SPauli Q L)) : run [] S = S := rfl

theorem run_append_single (ls : List (CircuitInstr Q × L)) (il : CircuitInstr Q × L)
    (S : List (SPauli Q L)) : run (ls ++ [il]) S = stepI il.1 il.2 (run ls S) := by
  simp [run]

theorem run_append (ls ls' : List (CircuitInstr Q × L)) (S : List (SPauli Q L)) :
    run (ls ++ ls') S = run ls' (run ls S) := by
  simp [run]

end FTQCLean.Tower.Tableau
