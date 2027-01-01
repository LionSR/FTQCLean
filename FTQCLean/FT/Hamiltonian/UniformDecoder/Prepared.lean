/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Tracker

/-!
# Lemma 15.7: circuits whose waits act on prepared qubits

The simulation `QHam.ftW E σ` of Gottesman's Lemma 15.7 is the simulation of `E.fixC`, in which
every wait of `E` on a qubit that is not yet prepared is a preparation in the basis of the wait.
A wait on a qubit before its preparation is not a location of the book's circuits, whose qubits
enter at their preparation. When every location of `E`, waits included, acts on qubits prepared
before it (`CSSTower.PrepFirstS ∅ E.prog`), `E.fixC` has the program of `E`
(`QHam.fixC_prog_of_prepFirstS`), the live locations are the preparations and the measurements
of `E`, and the decoded cells of the other locations are `0` (`QHam.dCfg_cell_of_prepFirstS`).

## Main statements

* `CSSTower.fixP_of_prepFirstS`: a program acting on prepared qubits has no wait to convert.
* `QHam.fixC_prog_of_prepFirstS`: then `E.fixC` has the program of `E`.
* `QHam.dCfg_cell_of_prepFirstS`: the decoded cells off the preparations and the measurements.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **A program whose locations act on prepared qubits has no wait to turn into a
preparation**: if every location acts on qubits of `T` or prepared earlier, `fixP T` is the
identity. -/
theorem fixP_of_prepFirstS {T : Finset Q} {P : List (L × Op Q)} (h : PrepFirstS (↑T) P) :
    fixP T P = P := by
  induction P generalizing T with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      simp only [fixP]
      rw [ih (by rw [Finset.coe_insert]; exact h)]
    | cnot a b hab =>
      simp only [fixP]
      rw [ih h.2.2]
    | meas q =>
      simp only [fixP]
      rw [ih h.2]
    | wait q =>
      simp only [fixP, Finset.mem_coe.mp h.1, ↓reduceIte]
      rw [ih h.2]

end CSSTower

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **A circuit whose locations act on prepared qubits is its own conversion**: if every
location of `E`, waits included, acts on qubits prepared before it, `E.fixC` has the program
of `E`. -/
theorem fixC_prog_of_prepFirstS (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog) :
    E.fixC.prog = E.prog := by
  rw [STower.Circuit.fixC_prog]
  exact fixP_of_prepFirstS (by rw [Finset.coe_empty]; exact hW)

/-- **The decoded cells off the preparations and the measurements of `E` are `0`** when every
location of `E`, waits included, acts on prepared qubits: such a location is not live. -/
theorem dCfg_cell_of_prepFirstS (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (p : Cfg (ftW E σ).L (ftW E σ).Q) (l : E.L)
    (hl : ¬ ∃ x ∈ E.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)) :
    ((starFam E σ).dCfg (IsLive E) p).1 l = false :=
  (starFam E σ).dCfg_mem (IsLive E) p l fun ⟨x, hx, hxl, hpm⟩ =>
    hl ⟨x, by rw [fixC_prog_of_prepFirstS E hW] at hx; exact hx, hxl, hpm⟩

end QHam
