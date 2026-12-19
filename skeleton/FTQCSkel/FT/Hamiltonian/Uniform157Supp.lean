/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Lift
import FTQCSkel.FT.Hamiltonian.Uniform157SymFr

/-!
# Lemma 15.7: the support of the ideal run

On the configurations of the ideal run of the Steane simulation, in the basis of the
\*-decoder, the tracked frame estimates of all the blocks decode to `0` (the records of the
comparisons are words of the simplex code and those of the EC gadgets are words of the Hamming
code), and the decoded cells of the waits that the simulation turns into preparations are `0`.

## Main statements

* `QHam.dec_e_of_runB0_ne_zero`, `QHam.dCfg_cell_of_runB0_ne_zero`: the support.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_supp size=L route=runB0_eq_decB and runC_ftW: on the ideal run of sft the records of the comparisons are words of the simplex code and those of the EC halves words of the Hamming code (the classical simulation exists_run_s without faults, or the stabilizers of act_code_prefix with signs), so every estimate of trackS is 0; the change of basis keeps the cells of the measurements
/-- **On the ideal run the frame estimates decode to `0`.** -/
theorem dec_e_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : dec ((starFam E σ).e i p) = false := by
  sorry

-- SKEL unit=g15.ls_supp size=M route=a cell off the preparations and the measurements of E is not live (dCfg is false there) or is a wait of E on an unprepared qubit turned into a preparation by fixC: its decoded cell is the decoded old block, the fresh block 0 (in the basis of the decoder the cells of the encoder hold the old block)
/-- **On the ideal run the decoded cells off the preparations and the measurements of `E`
are `0`.** -/
theorem dCfg_cell_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) (l : E.L)
    (hl : ¬ ∃ x ∈ E.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)) :
    ((starFam E σ).dCfg (IsLive E) p).1 l = false := by
  sorry

/-- On the ideal run the signs of the decoded frame estimates are `1`. -/
theorem sgE_zero_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (starFam E σ).sgE 0 is p = 1 := by
  simp [BlockFam.sgE, dec_e_of_runB0_ne_zero E σ hE hσ p hp]

end QHam
