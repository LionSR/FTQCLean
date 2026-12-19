/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Weights
import FTQCSkel.FT.Hamiltonian.Uniform157Basis
/-!
# Lemma 15.7: the \*-decoder of the Steane gadgets

The gadget half of the decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67): one level of the
Steane simulation with its waiting steps has the data of a \*-decoder in Heisenberg form, in
the basis in which the cells of the preparations of the positions `0`, `1`, `3` of the data
block of every preparation gadget are Hadamard transformed (`QHam.StarShiftB` with
`QHam.cellHad (QHam.prepCells E σ)`). In this basis the seven cells of the preparations of a
data block hold the block that the gadget replaces, in the basis of the preparation, like the
record of a transversal measurement. The decoded configuration is: on the cell of a
measurement, the record of the tracking decoder; on the cell of a preparation, the Steane
decoding of these seven cells in the frame tracked before the gadget; on a qubit, the Steane
decoding of the seven qubits of its block at the end in the frame tracked at the end; `0` on
the cells of the gates. The logical shifts are the products of the logical shifts of these
blocks of seven bits (`QHam.blockShift`). The fault runs with bad locations in `Ω` are fixed by
the logical stabilizers avoiding `Ω` because a good extended rectangle acts on the decoded
configuration as its ideal location (Section 14.4.2, the proof of Theorem 14.4 rectangle by
rectangle).

Without the change of basis the statement is false for the circuits that prepare a qubit used
before (see `FTQCSkel.FT.Hamiltonian.Uniform157Basis`).

## Main statements

* `QHam.exists_starShiftB`: the \*-decoder data of one level, in the changed basis.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_assemble size=L route=blocks of seven bits (Uniform157Shifts); Lemma 14.5
/-- **The \*-decoder of one level** (Lemma 15.7, eq. (15.67); Section 14.4.2): one level of the
Steane simulation with its waiting steps has, after the Hadamard transform of the cells of the
preparations of its data blocks, decoded configurations and logical shifts for which the
fault runs with bad locations in `Ω` are fixed by the logical stabilizers avoiding `Ω`, for
every `Ω`. -/
theorem exists_starShiftB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ S : StarShiftB E σ, S.B = cellHad (prepCells E σ) :=
  sorry

end QHam
