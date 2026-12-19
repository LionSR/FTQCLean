/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157PauliB

/-!
# Lemma 15.7: the flips of the blocks of the decoder, in the basis of the circuit

The \*-decoder reads the run of the simulation after a change of basis (`QHam.decB`): a
Hadamard transform of three cells of every encoder of a preparation, and the disentangling of
the measured ancillas. A flip of cells and qubits after this change of basis is, before it, a
Pauli frame with explicit phases (`QHam.flFrame`): a flipped cell of the Hadamard transform
gives the sign of its value, a flipped cell of a measurement in the basis `Z` flips its measured
qubit, and a flipped cell of a measurement in the basis `X` gives the sign of its measured
qubit. No constant appears.

## Main statements

* `QHam.decB_shift`: the amplitude after the change of basis at a flipped configuration.
* `QHam.starFam_fl_eq`: the flips of the blocks of the \*-decoder are such flips.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The frame, before the change of basis of the decoder, of the flip of the cells `T` and of
the qubits `x` after it.** -/
noncomputable def flFrame (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2) : PFrame (ftW E σ).L (ftW E σ).Q where
  flip := fun l => if l ∈ prepCells E σ then false else T l
  cph := fun l b => if l ∈ prepCells E σ ∧ T l = true ∧ b = true then -1 else 1
  pauli := ⟨x + mCopy E σ T, mZ E σ T, 0⟩

/-- The cells of the block `i` of the \*-decoder flipped by the word `d`. -/
noncomputable def blkT (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) : (ftW E σ).L → Bool :=
  Sum.elim (fun l => cellWord (liveCell E σ l.val) d) (fun _ => 0) i

/-- The qubits of the block `i` of the \*-decoder flipped by the word `d`. -/
noncomputable def blkX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) : (ftW E σ).Q → F2 :=
  Sum.elim (fun _ => 0) (fun q => qubWord (dataQub E σ q) d) i

/-- The flip of a block of the \*-decoder is the flip of its cells and of its qubits. -/
theorem starFam_fl_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).fl i d p = (p.1 + blkT E σ i d, p.2 + blkX E σ i d) := by
  rcases i with l | q <;> simp [starFam, blkT, blkX, flCells, flQubs]

-- SKEL unit=g15.ls_symfr size=S route=a data qubit (inl q, j) is not a measured ancilla (inr (inl (l, 0)), j); unfold qubWord, dataQub, ancQub
/-- The flips of a block do not touch the measured ancillas. -/
theorem blkX_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (d : W7) (l : E.L) (j : Fin 7) :
    blkX E σ i d (ancQub E σ l j) = 0 := by
  sorry

-- SKEL unit=g15.ls_symfr size=M route=the Hadamard transform of cells: reindex the sum by the flip off prepCells, cellSign at a flipped register gives the sign of the summed register on the flipped cells of prepCells
/-- **A flip after the Hadamard transform of the cells of `C`** is, before it, the flip off `C`
and the sign of the flipped cells of `C`. -/
theorem cellHad_shift {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (C : Finset L) (T : L → Bool) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C ξ (p.1 + T, p.2) =
      cellHad C (fun r => (∏ l ∈ C, if T l && r.1 l then (-1 : ℂ) else 1) *
        ξ (r.1 + fun l => if l ∈ C then false else T l, r.2)) p := by
  sorry

-- SKEL unit=g15.ls_symfr size=M route=unfold decB = measUncopy after cellHad; mSign at the flipped configuration is mSign times the sign of mZ T on the qubits (hx); mShift of the flip adds mCopy T; then cellHad_shift and act_eq_mono, the Pauli part depends on the qubits only
/-- **The amplitude after the change of basis of the decoder at a flipped configuration** is
the amplitude of the run moved by the frame `QHam.flFrame`, for a flip of qubits off the
measured ancillas of the measurements in the basis `X`. -/
theorem decB_shift (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2)
    (hx : ∀ l i, measKind E l = some true → x (ancQub E σ l i) = 0)
    (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    decB E σ ξ (p.1 + T, p.2 + x) = decB E σ ((flFrame E σ T x).act ξ) p := by
  sorry

-- SKEL unit=g15.ls_symfr size=S route=runB0 is decB of the run with trivial faults, which is the ideal run (the step h₀ of exists_runB_eq in Uniform157PauliB)
/-- The ideal run in the basis of the decoder is the change of basis of the ideal run. -/
theorem runB0_eq_decB (E : STower.Circuit Out) (σ : E.L → ℕ) :
    runB0 E σ = decB E σ (runC (ftW E σ).prog (idealM (ftW E σ))) := by
  sorry

end QHam
