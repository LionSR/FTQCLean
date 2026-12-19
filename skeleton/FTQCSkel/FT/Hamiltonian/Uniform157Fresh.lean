/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.LevelReduction

/-!
# Lemma 15.7: circuits without re-preparation

In the model of `QCoh`, a preparation records in its cell the value that the qubit had before,
and the spacetime stabilizers of a circuit read and flip this cell. The \*-decoder of one level
of the Steane simulation (Gottesman, Section 14.4.2) is stated in
`FTQCSkel.FT.Hamiltonian.Uniform157FreshStar` for the circuits in which every preparation acts
on a qubit on which no earlier location acts (`QHam.PrepFresh`). This file defines the
condition and shows that it passes from a circuit to its simulation with waiting steps
(`QHam.prepFresh_ftW`): the ancilla blocks of a gadget are its own, a data block is prepared
by the gadget of the preparation of its qubit, and a waiting step never precedes the first
location of its qubit.

## Main definitions

* `QHam.PrepFresh`: no preparation of a qubit that was used before.

## Main statements

* `QHam.prepFresh_ftW`: the simulation of a circuit without re-preparation has none.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312); Definition 10.6 and Section 13.1 (the gadgets of the simulation).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **No preparation of a used qubit**: along the program, every preparation acts on a qubit
outside the set `U` of the qubits on which an earlier location acts. -/
def PrepFresh {L Q : Type} : Set Q → List (L × Op Q) → Prop
  | _, [] => True
  | U, x :: P => (∀ q, x.2 = .prep q → q ∉ U) ∧ PrepFresh (U ∪ {q | q ∈ x.2.supp}) P

/-- A program without preparation has no re-preparation. -/
theorem prepFresh_of_forall_ne {L Q : Type} :
    ∀ (P : List (L × Op Q)) (U : Set Q), (∀ x ∈ P, ∀ q, x.2 ≠ .prep q) → PrepFresh U P
  | [], _, _ => trivial
  | x :: P, _, h =>
    ⟨fun q hq => absurd hq (h x List.mem_cons_self q),
      prepFresh_of_forall_ne P _ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

-- SKEL unit=g15.ls_fresh size=L route=first location of every physical qubit; order kept by wprog
/-- **The simulation of a circuit without re-preparation has no re-preparation**: if every
preparation of `E`, after its waits on unprepared qubits are turned into preparations, acts on
a qubit that no earlier location acts on, the same holds for one level of the Steane simulation
of `E` with its waiting steps. -/
theorem prepFresh_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (hF : PrepFresh ∅ E.fixC.prog) : PrepFresh ∅ (ftW E σ).fixC.prog :=
  sorry

end QHam
