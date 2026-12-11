/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftStep
import FTQCSkel.FT.Hamiltonian.WaitFill

/-!
# Spacetime stabilizers of a circuit with its waiting steps

Lemma 15.7 is proved in the library through spacetime stabilizers avoiding the fault paths
(`QCoh.Stab`) and their binary symplectic shadows (`QCoh.SPath`). This file carries them from a
scheduled circuit to the circuit with its waiting steps as locations (`QHam.wfill`): a stabilizer
avoiding a set `Ψ` of locations gives a stabilizer of the filled circuit avoiding every set of
its locations attributed to `Ψ`. A wait attributed to a location of `Ψ` sits on a qubit on which
the stabilizer is trivial after that location, and stays trivial until the next location on the
qubit.

## Main statements

* `QHam.spath_wfill`: the statement for binary symplectic paths.
* `QHam.stab_wfill`: the statement for spacetime stabilizers, with the same flips of the cells
  of the circuit.
* `QHam.regRec_wfill`: the register of the filled circuit restricts to that of the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), for the locations of Definition 15.2 (p. 308).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

variable {Out : Type}

-- SKEL unit=g15.wait_stab size=S route=qupd writes the cells of measurements only; F.nodup
/-- **The register of the filled circuit**, at the cells of the circuit, is the register of the
circuit. -/
theorem regRec_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (s : (wfill F τ).L → Bool)
    (l : F.L) :
    regRec (wfill F τ).prog s (Sum.inl l) = regRec F.prog (fun l => s (Sum.inl l)) l := by
  sorry

-- SKEL unit=g15.wait_stab size=L route=swap adjacent disjoint steps (sstep_frame), insert waits
/-- **Binary symplectic paths of the filled circuit**: a path of `F` avoiding `Ψ` is, with no
flip at the waits, a path of the filled circuit avoiding every set of locations attributed to
`Ψ`. -/
theorem spath_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    {Ψ : Finset F.L} {w w' : (F.Q → F2) × (F.Q → F2)} {Fl : F.L → Bool}
    (h : SPath F.basis F.had F.ph Ψ F.prog w w' Fl) (A : Finset (wfill F τ).L)
    (hA : A.image (wattr F.prog τ) ⊆ Ψ) :
    SPath (wfill F τ).basis (wfill F τ).had (wfill F τ).ph A (wfill F τ).prog w w'
      (Sum.elim Fl fun _ => false) := by
  sorry

-- SKEL unit=g15.wait_stab size=M route=spath_of_achain, spath_wfill, exists_achain_of_spath
/-- **Spacetime stabilizers of the filled circuit**: a spacetime stabilizer of `F` avoiding `Ψ`
gives a spacetime stabilizer of the filled circuit avoiding every set of locations attributed to
`Ψ`, with the same flips of the cells of `F`. -/
theorem stab_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    {Ψ : Finset F.L} {V : PFrame F.L F.Q} (hV : Stab F Ψ V) (A : Finset (wfill F τ).L)
    (hA : A.image (wattr F.prog τ) ⊆ Ψ) :
    ∃ V' : PFrame (wfill F τ).L (wfill F τ).Q, Stab (wfill F τ) A V' ∧
      ∀ l : F.L, V'.flip (Sum.inl l) = V.flip l := by
  sorry

end QHam
