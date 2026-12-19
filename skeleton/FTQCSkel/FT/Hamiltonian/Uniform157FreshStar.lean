/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Star
import FTQCSkel.FT.Hamiltonian.Uniform157Fresh

/-!
# Lemma 15.7: the \*-decoder of one level for circuits without re-preparation

The decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67), is the ideal \*-decoder of
Section 14.4.2. In the model of `QCoh`, a preparation records in its cell the value that the
qubit had before, and the spacetime stabilizers of a circuit read and flip this cell. At a
preparation of a qubit that was used before, the gadget of the preparation reads the logical
value of the old block from the cells of the four physical preparations of `|0⟩` of its
encoder; their positions contain one representative of the logical operator and no check, so
a single fault before the gadget changes the value read. The decoded value of such a cell is
not protected, and the decoder that reads the cells through the tracked frames
(`STower.trackS`) does not have the property `fix` of `QHam.StarShift` for the stabilizers
reading the cell (a qubit measured and prepared again is an example). This file states the
\*-decoder data under the hypothesis that excludes this case (`QHam.PrepFresh`).

**Restricted:** the statements of this file assume `QHam.PrepFresh`, which is not a hypothesis
of Lemma 15.7. The hypothesis passes to all levels (`QHam.prepFresh_ftW`).

## Main statements

* `QHam.exists_starShift_of_prepFresh`: the \*-decoder data of one level.
* `QHam.exists_uniformDecoder_of_prepFresh`: a decoder for all sets of locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_assemble size=L route=tracked decoding and block shifts; Pauli faults; 14.5
/-- **The \*-decoder of one level, without re-preparation** (Lemma 15.7, eq. (15.67);
Section 14.4.2). **Restricted:** every preparation of the circuit, after its waits on
unprepared qubits are turned into preparations, acts on a qubit that no earlier location acts
on. One level of the Steane simulation with its waiting steps then has decoded configurations
and logical shifts for which the fault runs with bad locations in `Ω` are fixed by the logical
stabilizers avoiding `Ω`, for every `Ω`. -/
theorem exists_starShift_of_prepFresh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (hF : PrepFresh ∅ E.fixC.prog) : Nonempty (StarShift E σ) :=
  sorry

/-- **Lemma 15.7, the ideal operation outside `Ω`, with one decoder, without re-preparation**
(eq. (15.67)). **Restricted:** as `QHam.exists_starShift_of_prepFresh`. -/
theorem exists_uniformDecoder_of_prepFresh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (hF : PrepFresh ∅ E.fixC.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec :=
  (exists_starShift_of_prepFresh E σ hE hσ hF).elim fun S => S.exists_uniformDecoder hE

end QHam
