/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.PauliB
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Fact
/-!
# Lemma 15.7: the decoded deviation of a run with Pauli faults commutes with the stabilizers

Lemma 14.5 on Pauli frames, up to the blocks of the \*-decoder. A pattern of Pauli faults of
the simulation moves the ideal run by its frame (`QHam.bfr`). On a configuration of the ideal
run, the shift of the frame changes the decoded configuration, and the frame at a block
changes the decoded bit of the frame estimate of the block. These two changes are the
deviation of the decoded run: the flips and the signs that a pattern of Pauli faults of `E` at
the locations of the bad rectangles produces, up to the frame of a spacetime stabilizer of
`E` without faults (the measured ancilla of a measurement gadget is fixed by its logical
operator, so that a fault in its encoder may move a logical operator from the ancilla to the
data block after the gadget), and up to flips of the cells of the first preparations of
qubits in the basis `X`, which no spacetime stabilizer reads. A spacetime stabilizer `V` of
`E` avoiding the bad locations commutes with both, which is the statement
`QHam.mono_dCfg_sh`: the phase of `V` at the decoded configuration, with the signs of the
decoded frames of the blocks that `V` flips, is the same before and after the shift.

## Main statements

* `QHam.Stab.mono_gfr`: a spacetime stabilizer commutes with the Pauli frame of the faults that
  it avoids.
* `QHam.mono_dCfg_sh`: the phase of a spacetime stabilizer avoiding `Ω` at the decoded
  configuration does not see the faults of a fault path with bad locations in `Ω`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **A spacetime stabilizer commutes with the Pauli frame of the faults that it avoids**: for
a spacetime stabilizer `V` of a circuit `D` avoiding `A` and a pattern of Pauli faults
supported on `A`, the phase of `V` and the sign of the frame of the faults commute at every
configuration that the shift of the frame sends into the ideal run. -/
theorem Stab.mono_gfr {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (hV : Stab D A V) {G : D.L → GFault D.Q} (hG : GSupp D A G) (p : Cfg D.L D.Q)
    (hp : runC D.prog (idealM D) ((gfr D G).sh p) ≠ 0) :
    (gfr D G).sgn p * V.mono ((gfr D G).sh p) = V.mono p * (gfr D G).sgn (V.shiftE p) := by
  obtain ⟨ε, hε, hrun⟩ := exists_runC_gpM_eq D G
  have h1 := congrFun (hV.act_runC (Finset.Subset.refl A) (gpM_mem_frames D hG)) p
  have h2 := congrFun (hV.act_runC (Finset.empty_subset A) (idealM_mem_frames D ∅))
    ((gfr D G).sh p)
  rw [PFrame.act_eq_mono] at h1 h2
  have hc : (gfr D G).sh (V.shiftE p) = V.shiftE ((gfr D G).sh p) :=
    Prod.ext (add_right_comm _ _ _) (add_right_comm _ _ _)
  have h1' : V.mono p * runC D.prog (gpM D G) (V.shiftE p) = runC D.prog (gpM D G) p := h1
  have h2' : V.mono ((gfr D G).sh p) * runC D.prog (idealM D) (V.shiftE ((gfr D G).sh p)) =
      runC D.prog (idealM D) ((gfr D G).sh p) := h2
  rw [hrun, hrun, hc, ← h2'] at h1'
  have h0 : runC D.prog (idealM D) (V.shiftE ((gfr D G).sh p)) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2'
    exact hp h2'.symm
  refine mul_right_cancel₀ (mul_ne_zero hε h0) ?_
  linear_combination -h1'

/-- **The phase of a spacetime stabilizer at the decoded configuration does not see the
faults of the good rectangles** (Lemma 15.7, eq. (15.63); Lemma 14.5): for a spacetime
stabilizer `V` of `E` avoiding `Ω`, a pattern of Pauli faults of the simulation on a fault path
with bad locations in `Ω`, and a configuration `p` of the ideal run in the basis of the
decoder, the phase of `V` at the decoded configuration of `p` times the signs of the decoded
frame estimates of the blocks that `V` flips is the phase of `V` at the decoded configuration
of `p` shifted by the frame of the faults, times the signs of the decoded sums of the frame
estimates and the frames of the faults at these blocks. Every location of `E`, waits
included, acts on prepared qubits (`hW`). -/
theorem mono_dCfg_sh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    V.mono ((starFam E σ).dCfg (IsLive E) p) *
        (starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p =
      V.mono ((starFam E σ).dCfg (IsLive E) ((bfr E σ G).sh p)) *
        (starFam E σ).sgE ((bfr E σ G).word E σ) (flipped E (V.flip, V.pauli.x))
          ((bfr E σ G).sh p) := by
  obtain ⟨G', δ, hG', hδ, hd, hs⟩ := exists_dev E σ hW hσ hΦ hG p hp
  exact mono_dCfg_sh_of_dev E σ hV (bfr E σ G) ((bfr E σ G).word E σ) p hG' δ
    (Stab.mono_add_freshX hV hδ) hd hs

end QHam
