/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Lift
import FTQCLean.FT.Hamiltonian.UniformDecoder.Normal
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftX
/-!
# Lemma 15.7: the lift of a spacetime stabilizer on the ideal run

The ideal run of one level of the Steane simulation, in the basis of the \*-decoder
(`QHam.runB0`), has the symmetry of every spacetime stabilizer `V` of `E`, lifted to the blocks
of the decoder: its amplitude at a configuration is the phase of `V` at the decoded
configuration, times the signs of the decoded frame estimates of the blocks that `V` flips,
times its amplitude at the configuration with these blocks flipped by representatives of the
logical operator (`QHam.exists_lift_runB0`).

The lift is the spacetime stabilizer of the simulation that carries, on the data block of
every qubit, the logical operator of the frame of `V` on a fixed line of the Fano plane,
through the transversal gates, and that takes the same line from the encoder of every verified
ancilla, so that it flips no cell of an EC gadget or of a comparison; at a measurement and at
a preparation of `E` it flips or reads the seven cells of the block; in the basis of the
decoder the measured qubits do not move. On the ideal run the cells of every block are a
codeword in the tracked frame, so that the phase of the lift is the phase of `V` at the
decoded configuration.

## Main statements

* `QHam.exists_lift_runB0`: the lift on the ideal run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2; Sections 12.3 and 13.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The lift of a spacetime stabilizer on the ideal run** (Lemma 15.7, eq. (15.63), without
faults; Section 14.4.2): for a spacetime stabilizer `V` of `E` there are representatives `o`
of the logical operator on the blocks such that the ideal run, in the basis of the decoder, is
its value at the configuration with the blocks that `V` flips flipped by the representatives,
times the phase of `V` at the decoded configuration and the signs of the decoded frame
estimates of these blocks. Every location of `E`, waits included, acts on prepared qubits
(`hW`). -/
theorem exists_lift_runB0 (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) :
    ∃ o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7), ∀ p,
      runB0 E σ p = V.mono ((starFam E σ).dCfg (IsLive E) p) *
        ((starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p *
          runB0 E σ ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x)) p)) := by
  obtain ⟨g, z₀, hc, hx, -, hm⟩ := exists_xfr_of_stab hV
  obtain ⟨o, h0, h1⟩ := lift_xfr E σ hW hσ g z₀
  refine ⟨o, fun p => ?_⟩
  rw [hc, hx]
  by_cases hp : runB0 E σ p = 0
  · rw [hp, h0 p hp, mul_zero, mul_zero]
  · rw [sgE_zero_of_runB0_ne_zero E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ p hp,
      one_mul, hm _ (dCfg_cell_of_prepFirstS E σ hW p)]
    exact h1 p hp

end QHam
