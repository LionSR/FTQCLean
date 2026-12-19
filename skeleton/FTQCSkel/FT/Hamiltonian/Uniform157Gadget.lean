/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157Star
import FTQCSkel.FT.Hamiltonian.Uniform157Weights

/-!
# Lemma 15.7: the \*-decoder of the Steane gadgets

The gadget half of the decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67): one level of the
Steane simulation with its waiting steps has the data of a \*-decoder in Heisenberg form
(`QHam.StarShift`). The decoded configuration is the record of the tracking decoder on the
cells and the Steane decoding, in the tracked frame, of the final blocks; the logical shifts
are the logical flips of the blocks with their syndrome corrections; the fault runs with bad
locations in `Ω` are fixed by the logical stabilizers avoiding `Ω` because a good extended
rectangle acts on the decoded configuration as its ideal location (Section 14.4.2, the proof
of Theorem 14.4 rectangle by rectangle). A logical shift is not a product of flips of blocks:
it is the combination of the lifts of the shift over the representatives of the logical
operators at the locations, with the weights of `QHam.starWt`.

## Main statements

* `QHam.exists_starShift`: the \*-decoder data of one level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.lu_gadget size=L route=weighted lifts over odd representatives (Uniform157Weights)
/-- **The \*-decoder of one level** (Lemma 15.7, eq. (15.67); Section 14.4.2): one level of the
Steane simulation with its waiting steps has decoded configurations and logical shifts for
which the fault runs with bad locations in `Ω` are fixed by the logical stabilizers avoiding
`Ω`, for every `Ω`. -/
theorem exists_starShift (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) : Nonempty (StarShift E σ) :=
  sorry

end QHam
