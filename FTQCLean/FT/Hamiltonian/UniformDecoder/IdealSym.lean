/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.CodeCells
/-!
# Lemma 15.7: the symmetry of the ideal run under the stabilizers of the code

The ideal run of one level of the Steane simulation, in the basis of the \*-decoder
(`QHam.runB0`), is invariant under the flips of a block by the words of the simplex code (the
stabilizers of the Steane code), for every block that a spacetime stabilizer of `E` flips:

* the seven cells of the measurement of the gadget of a measurement: the flip is the
  stabilizer of the code on the ancilla before its measurement, which fixes the verified
  ancilla and commutes with the coupling; in the basis of the decoder the measured qubits do
  not move;
* the seven cells of the preparations of the data block of the gadget of a preparation, when a
  stabilizer of `E` flips the cell of the preparation: either the qubit was prepared before,
  and the flip is the stabilizer of the code on the block that the gadget replaces, or the
  qubit is unprepared and the preparation is in the basis `X`, and the seven cells, the record
  of `|0⟩` in the basis `X`, take all values with the same amplitude;
* the seven qubits of the data block of a qubit at the end, when a stabilizer of `E` flips the
  qubit: the qubit was prepared, and the flip is the stabilizer of the code on its block.

Each of these is a spacetime stabilizer of the simulation that flips nothing else: through a
transversal gate and through the two halves of an EC gadget a stabilizer of the code on the
data blocks comes from stabilizers of the code on the data blocks and on the verified
ancillas.

## Main statements

* `QHam.runB0_fl_exact`: the symmetry.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67); Section 14.4.2; Sections 12.3 and 13.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The ideal run is invariant under the stabilizers of the code on the blocks that a
spacetime stabilizer flips** (Lemma 15.7, eq. (15.67); Section 14.4.2): for a spacetime
stabilizer `V` of `E`, every block of the \*-decoder that `V` flips and every word `d` of the
simplex code, the ideal run in the basis of the decoder has the same amplitude at a
configuration and at the configuration with the block flipped by `d`. -/
theorem runB0_fl_exact (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) :
    ∀ i ∈ flipped E (V.flip, V.pauli.x), ∀ d : W7, Exact d false →
      ∀ p, runB0 E σ ((starFam E σ).fl i d p) = runB0 E σ p := by
  intro i hi d hd p
  have hfix : (flFrame E σ (blkT E σ i d) (blkX E σ i d)).act
      (runC (ftW E σ).prog (idealM (ftW E σ))) = runC (ftW E σ).prog (idealM (ftW E σ)) := by
    rcases i with l | q
    · exact act_flFrame_cells E σ hE hσ hV l hi d hd
    · exact act_flFrame_data E σ hE hσ hV q hi d hd
  rw [starFam_fl_eq, runB0_eq_decB,
    decB_shift E σ _ _ (fun l j _ => blkX_ancQub E σ i d l j), hfix]

end QHam
