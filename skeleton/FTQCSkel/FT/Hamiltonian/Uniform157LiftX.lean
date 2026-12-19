/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Lift
import FTQCSkel.FT.Hamiltonian.Uniform157SymFr
import FTQCSkel.FT.Hamiltonian.Uniform157Exact
import FTQCSkel.FT.Hamiltonian.Uniform157Supp

/-!
# Lemma 15.7: the lift of the exact frames on the ideal run

An exact frame of `E` (`QHam.xfr`) lifts to the simulation: with a fixed word of odd weight of
the Hamming code on every block, the transversal gates commute exactly with the lifted Pauli
operator, phase included, and on the configurations of the ideal run the phase of the lifted
frame is the phase of the frame of `E` at the decoded configuration (`QHam.lift_xfr`).

## Main statements

* `QHam.lift_xfr`: the lift of an exact frame on the ideal run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_lift size=L route=the exact frame of the simulation (xRun on sft E.fixC, sources at the encoders and at the ancillas) with the invariant after every block: the operator is the lift of the operator of E with one odd word of the Hamming code per block, phase equal; then runC_xfr, runC_ftW, decB_shift for the flips and dec_e_of_runB0_ne_zero for the decoded bits
/-- **The lift of an exact frame on the ideal run** (Lemma 15.7, eq. (15.63), without faults;
Section 14.4.2): for an exact frame of `E` there are representatives `o` of the logical
operator on the blocks such that the flips of the blocks that the frame flips keep the
configurations of the ideal run, and on them the ideal run is its value at the flipped
configuration times the phase of the frame at the decoded configuration. -/
theorem lift_xfr (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (g : E.L → Bool)
    (z₀ : E.Q → F2) :
    ∃ o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7),
      (∀ p, runB0 E σ p = 0 →
        runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) := by
  sorry

end QHam
