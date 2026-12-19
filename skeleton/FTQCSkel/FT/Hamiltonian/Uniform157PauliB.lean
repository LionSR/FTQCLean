/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157Uncopy
import FTQCSkel.FT.Hamiltonian.Uniform157Pauli

/-!
# Lemma 15.7: the Pauli frame of a run in the basis of the \*-decoder

The run of the simulation `QHam.ftW E σ` with a pattern of Pauli faults, read in the basis of
the \*-decoder (`QHam.decB`), is the ideal run in that basis moved by a binary frame
(`QHam.bfr`, `QHam.exists_runB_eq`): the frame of the faults (`QHam.gfr`) with

* the flip and the sign bit exchanged on the cells of `QHam.prepCells` (the Hadamard
  transform);
* at the measured ancilla of a measurement in the basis `Z`, the flips of the cells added to
  the `X` bits of the measured qubits and the `Z` bits of the measured qubits added to the sign
  bits of the cells; at a measurement in the basis `X`, the flips of the cells added to the `Z`
  bits and the `X` bits added to the sign bits of the cells (`QHam.measUncopy`).

The frame of the run at a block of the \*-decoder (`QHam.BFr.word`) is the word of the sign
bits of its seven cells, or of the `Z` bits of its seven qubits: a flip of the block multiplies
the sign of the frame by the sign of the pairing with this word (`QHam.BFr.sgn_fl`).

## Main definitions

* `QHam.runB`, `QHam.runB0`: the run with Pauli faults and the ideal run, in the basis of the
  decoder.
* `QHam.bfr`: the frame of a pattern of faults in the basis of the decoder.
* `QHam.BFr.word`: the frame at a block.
* `QHam.flipped`: the blocks flipped by a shift of the configurations of `E`.
* `QHam.BlockFam.sgE`: the sign of the decoded frames of a list of blocks.

## Main statements

* `QHam.exists_runB_eq`: the run in the basis of the decoder is the ideal one moved by the
  frame.
* `QHam.BFr.sgn_fl`, `QHam.BFr.sh_fl`: the flips of the blocks against a frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The run of the simulation with a pattern of Pauli faults, in the basis of the decoder**
(`QHam.decB`). -/
noncomputable def runB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : Cfg (ftW E σ).L (ftW E σ).Q → ℂ :=
  decB E σ (runC (ftW E σ).prog (gpM (ftW E σ) G))

/-- **The ideal run of the simulation, in the basis of the decoder.** -/
noncomputable def runB0 (E : STower.Circuit Out) (σ : E.L → ℕ) :
    Cfg (ftW E σ).L (ftW E σ).Q → ℂ :=
  runB E σ fun _ => GFault.one _

/-- The list of the blocks of the \*-decoder flipped by a shift of the configurations of `E`. -/
noncomputable def flipped (E : STower.Circuit Out) (t : Cfg E.L E.Q) :
    List ({l : E.L // IsLive E l} ⊕ E.Q) :=
  (univ.filter fun i => cfgIdx (IsLive E) t i = true).toList

/-- **The sign of the decoded frames of a list of blocks**: for every block of the list, the
sign of the decoded bit of the sum of its frame estimate and the word `f` of the block. -/
def BlockFam.sgE {X ι : Type} (F : BlockFam X ι) (f : ι → W7) (is : List ι) (p : X) : ℂ :=
  (is.map fun i => if dec (F.e i p + f i) then (-1 : ℂ) else 1).prod

/-- The sign bits that the change of basis of the measured ancillas adds to the cells: on the
cells of a measurement in the basis `Z` the `Z` bits of its measured qubits, on those of a
measurement in the basis `X` their `X` bits. -/
noncomputable def mPh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : (ftW E σ).L → Bool :=
  fun c => ∑ l : E.L, ∑ i : Fin 7,
    if measCell E σ l i = c then
      (match measKind E l with
        | some false => boolOf (W.z (ancQub E σ l i))
        | some true => boolOf (W.x (ancQub E σ l i))
        | none => false)
    else false

/-- The `Z` bits that the change of basis of the measured ancillas adds to the qubits: on the
measured qubits of a measurement in the basis `X`, the flips of its cells. -/
noncomputable def mZ (E : STower.Circuit Out) (σ : E.L → ℕ) (s : (ftW E σ).L → Bool) :
    (ftW E σ).Q → F2 :=
  fun x => ∑ l : E.L, ∑ i : Fin 7,
    if measKind E l = some true ∧ ancQub E σ l i = x then bf (s (measCell E σ l i)) else 0

/-- **A binary frame of the simulation in the basis of the decoder**: the flip and the sign
bit are exchanged on the cells of `QHam.prepCells`, and the measured ancillas are disentangled
from the cells of their measurements. -/
noncomputable def BFr.toB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : BFr (ftW E σ).L (ftW E σ).Q where
  c := fun l => if l ∈ prepCells E σ then W.a l else W.c l
  a := fun l => xor (if l ∈ prepCells E σ then W.c l else W.a l) (mPh E σ W l)
  x := W.x + mCopy E σ W.c
  z := W.z + mZ E σ W.c

/-- **The Pauli frame of a run of the simulation, in the basis of the decoder.** -/
noncomputable def bfr (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : BFr (ftW E σ).L (ftW E σ).Q :=
  (gfr (ftW E σ) G).toB E σ

/-- **The frame at a block of the \*-decoder**: the word of the sign bits of the seven cells of
the block of a location, of the `Z` bits of the seven qubits of the data block of a qubit. -/
noncomputable def BFr.word (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : {l : E.L // IsLive E l} ⊕ E.Q → W7 :=
  Sum.elim (fun l j => W.a (liveCell E σ l.val j)) fun q j => boolOf (W.z (dataQub E σ q j))

-- SKEL unit=g15.ls_pauli size=M route=cellHad and measUncopy conjugate a frame; constants in ε
/-- **The run with Pauli faults in the basis of the decoder is the ideal run moved by its
frame** (Lemma 15.7, eq. (15.63); Section 14.4.2): up to a nonzero constant, the amplitude is
the sign of the frame times the ideal amplitude at the shifted configuration. -/
theorem exists_runB_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ p : Cfg (ftW E σ).L (ftW E σ).Q,
      runB E σ G p = ε * ((bfr E σ G).sgn p * runB0 E σ ((bfr E σ G).sh p)) :=
  sorry

-- SKEL unit=g15.ls_pauli size=S route=the seven cells (qubits) of a block are distinct
/-- **A flip of a block multiplies the sign of a frame by the sign of the pairing with the
frame at the block.** -/
theorem BFr.sgn_fl (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sgn ((starFam E σ).fl i u p) = (pairing u (W.word E σ i) : ℂ) * W.sgn p :=
  sorry

/-- The flips of the blocks commute with the shift of a frame. -/
theorem BFr.sh_fl (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sh ((starFam E σ).fl i u p) = (starFam E σ).fl i u (W.sh p) := by
  rcases i with l | q
  · simp only [starFam, Sum.elim_inl, flCells, BFr.sh, add_right_comm]
  · simp only [starFam, Sum.elim_inr, flQubs, BFr.sh, add_right_comm]

end QHam
