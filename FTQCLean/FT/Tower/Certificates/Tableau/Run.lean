/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Tableau.Signed
import FTQCLean.Clifford.Circuit

/-!
# The tableau run of a list of instructions

The Gottesman–Knill update, stated for the canonical non-adaptive circuit type `FlatCircuit`
(`Circuit/Dem.lean`) with outcomes indexed by positions; fragments inherit it along `Op.instr`
(`Tableau.frag_sound`). The update of a list of signed Pauli operators fixing a state, through
the instructions of a flat circuit (Gottesman, Procedure 6.4, Section 6.2.3):

* a Clifford gate `g` conjugates every operator: `p ↦ g p g†` (`CliffordGate.apply`), with the
  same sign mask;
* a measurement of a Pauli operator `M` at the position `n` keeps the operators commuting with
  `M`; if some operator `g` anticommutes with `M`, every other anticommuting operator `e` is
  replaced by `e g` (which commutes with `M`) and `g` is dropped; finally `M` with the sign
  of the position `n` is added (after it the state is fixed by `(-1)^{u n} M`).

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

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Whether `p` anticommutes with `M`. -/
def anti (M p : Pauli Q) : Bool := decide (Symp.form p.toSymp M.toSymp ≠ 0)

/-- The update of a measurement of `M` at the position `n`. -/
def measStep (M : Pauli Q) (n : ℕ) (S : List (SPauli Q)) : List (SPauli Q) :=
  match S.find? (fun e => anti M e.p) with
  | none => S ++ [⟨M, [n]⟩]
  | some g => S.filter (fun e => !anti M e.p) ++
      (S.filter (fun e => anti M e.p)).map (fun e => e.mul g) ++ [⟨M, [n]⟩]

/-- The update of one instruction at the position `n`. -/
def stepI : CircuitInstr Q → ℕ → List (SPauli Q) → List (SPauli Q)
  | .gate g, _, S => S.map fun e => ⟨g.apply e.p, e.r⟩
  | .mpp M, n, S => measStep M n S

/-- **The tableau run** of a flat circuit whose first instruction is at the position `k`, the
first instruction first. -/
def run : FlatCircuit Q → ℕ → List (SPauli Q) → List (SPauli Q)
  | [], _, S => S
  | i :: c, k, S => run c (k + 1) (stepI i k S)

@[simp] theorem run_nil (k : ℕ) (S : List (SPauli Q)) : run [] k S = S := rfl

theorem run_append (c c' : FlatCircuit Q) (k : ℕ) (S : List (SPauli Q)) :
    run (c ++ c') k S = run c' (k + c.length) (run c k S) := by
  induction c generalizing k S with
  | nil => simp
  | cons i c ih =>
    simp only [List.cons_append, run, ih, List.length_cons]
    congr 1
    omega

end FTQCLean.Tower.Tableau
