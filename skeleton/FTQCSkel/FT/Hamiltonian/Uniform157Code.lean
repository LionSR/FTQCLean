/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157SymFr
import FTQCSkel.FT.Hamiltonian.Uniform157Exact
import FTQCSkel.FT.Hamiltonian.Uniform157Fill

/-!
# Lemma 15.7: the stabilizers of the code fix the ideal run of the simulation

The ideal run of the Steane simulation is fixed by the stabilizers of the code on every data
block that has been prepared: after every block of the program (a gadget and its EC gadgets),
the `X` and the `Z` operators of the words of the simplex code on a prepared data block fix the
run (`QHam.act_code_prefix`). They come from the stabilizers of the encoders: through an EC
half and through a comparison of the verified preparation the operator is unchanged once the
stabilizers of the ancillas are added (the source bits of `QHam.xStep`).

The frames of the flips of the blocks of the \*-decoder (`QHam.flFrame`) fix the ideal run of
the simulation with waits: for the data block of a qubit this is the stabilizer of the code at
the end; for the cells of a measurement it is the stabilizer on the block before its coupling;
for the cells of the encoder of a preparation it is the stabilizer on the block that the
gadget replaces, or, at a first preparation in the basis `X`, the symmetry of the record of
`|0⟩` in the basis `X`.

## Main statements

* `QHam.act_code_prefix`: the stabilizers of the code fix the run after every block.
* `QHam.act_flFrame_data`: the frame of the flip of a data block fixes the run (the cells of
  the live locations are in `FTQCSkel.FT.Hamiltonian.Uniform157CodeCells`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.67); Section 14.4.2; Sections 12.3 and 13.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_code size=L route=induction on the prefix by blocks with foldl_slotC_xRun: a prep gadget creates the stabilizers from the sources of its encoder (verified by the comparisons), a transversal gate maps the stabilizers of its blocks to products of stabilizers, a measurement gadget and the EC halves keep the operator once the stabilizers of the ancillas are added
/-- **The stabilizers of the code fix the run after every block of the program** (Sections
12.3 and 13.1.2): for a prefix of the program of `E`, a qubit prepared in it and a word `d` of
the simplex code, the operator `X` (`t = false`) or `Z` (`t = true`) of `d` on the data block
of the qubit fixes the ideal run of the blocks of the prefix. -/
theorem act_code_prefix (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog)
    (P₁ P₂ : List (E.fixC.L × Op E.fixC.Q)) (h : E.fixC.prog = P₁ ++ P₂) (q : E.Q)
    (hq : ∃ x ∈ P₁, x.2 = Op.prep q) (d : W7) (hd : Exact d false) (t : Bool) :
    (⟨0, fun _ _ => 1, if t then ⟨0, qubWord (dataQub E σ q) d, 0⟩
        else ⟨qubWord (dataQub E σ q) d, 0, 0⟩⟩ : PFrame (sft E.fixC).L (sft E.fixC).Q).act
        (runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC))) =
      runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC)) := by
  sorry

-- SKEL unit=g15.ls_code size=M route=a flipped qubit of a stabilizer of E is prepared (the X bits start at 0 and PrepFirstH); act_code_prefix at the whole program with t = false, then act_runC_ftW; flFrame of a flip of data qubits is the pure X frame
/-- **The flip of the data block of a qubit that a stabilizer flips fixes the ideal run.** -/
theorem act_flFrame_data (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (q : E.Q)
    (hq : Sum.inr q ∈ flipped E (V.flip, V.pauli.x)) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inr q) d) (blkX E σ (Sum.inr q) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  sorry

end QHam
