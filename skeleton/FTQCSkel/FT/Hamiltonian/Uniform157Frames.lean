/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157Tracker
import FTQCSkel.FT.Hamiltonian.Uniform157Lift
import FTQCLean.FT.Hamiltonian.Uniform157Span

/-!
# Lemma 15.7: one lift of a spacetime stabilizer through the blocks of the \*-decoder

The gadget content of the decoder `𝒟` of Gottesman's Lemma 15.7, eq. (15.67), for the runs of
the simulation with Pauli faults: a spacetime stabilizer `V` of `E` avoiding `Ω` lifts, on
every run of the simulation `QHam.ftW E σ` whose faults are Pauli operators with flips of the
cells on a fault path with bad locations in `Ω`, to the flips of the blocks of the \*-decoder
(`QHam.starFam`) that `V` flips, by representatives of the logical operator, with the phase of
`V` at the decoded configuration and the signs of the frames of the blocks
(`QHam.exists_lift_gpM`). The frames are those of the Pauli faults of the run: for every block
that `V` flips, the run in the basis of `QHam.prepCells` is multiplied by the sign of the
pairing with the frame under the flips of the block by the stabilizers of the code.

This is Lemma 14.5 on Pauli frames, up to the blocks of the decoder: a good extended rectangle
maps the tracked frames of its blocks to tracked frames that differ from the frames of the run
by at most one error and a stabilizer of the code, the decoded bit of a measurement or of a
replaced block is then the bit that the ideal location writes, and the frame of `V` is trivial
on the qubits of the bad locations.

## Main statements

* `QHam.exists_lift_gpM`: the lift, on the runs with Pauli faults.
* `QHam.fix_gpM`: the logical image of `V` fixes these runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- The list of the blocks of the \*-decoder flipped by a shift of the configurations of `E`. -/
noncomputable def flipped (E : STower.Circuit Out) (t : Cfg E.L E.Q) :
    List ({l : E.L // IsLive E l} ⊕ E.Q) :=
  (univ.filter fun i => cfgIdx (IsLive E) t i = true).toList

/-- **The run of the simulation with a pattern of Pauli faults, in the basis of the decoder**:
after the Hadamard transform of the cells of the preparations of the data blocks. -/
noncomputable def runB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : Cfg (ftW E σ).L (ftW E σ).Q → ℂ :=
  cellHad (prepCells E σ) (runC (ftW E σ).prog (gpM (ftW E σ) G))

-- SKEL unit=g15.ls_frames size=L route=Lemma 14.5 on Pauli frames, location by location of E
/-- **One lift of a spacetime stabilizer through the blocks of the \*-decoder** (Lemma 15.7,
eq. (15.63); Lemma 14.5): for a spacetime stabilizer `V` of `E` avoiding `Ω` and a pattern of
Pauli faults of the simulation on a fault path with bad locations in `Ω`, there are frames `f`
of the blocks, which no flip of a block changes, and representatives `o` such that

* for every block that `V` flips, the flips of the block by the stabilizers of the code
  multiply the run, in the basis of the decoder, by the signs of their pairing with its frame;
* the run is its value at the configuration with the blocks that `V` flips flipped by the
  representatives, times the phase of `V` at the decoded configuration and the signs of the
  flips in the frames `f`. -/
theorem exists_lift_gpM (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G) :
    ∃ (f : {l : E.L // IsLive E l} ⊕ E.Q → Cfg (ftW E σ).L (ftW E σ).Q → W7)
      (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7)),
      (∀ i j u p, f i ((starFam E σ).fl j u p) = f i p) ∧
      (∀ i ∈ flipped E (V.flip, V.pauli.x), ∀ d : W7, Exact d false → ∀ p,
        (pairing d (f i p) : ℂ) * runB E σ G ((starFam E σ).fl i d p) = runB E σ G p) ∧
      ∀ p, runB E σ G p = V.mono ((starFam E σ).dCfg (IsLive E) p) *
        ((starFam E σ).sgL f o (flipped E (V.flip, V.pauli.x)) p *
          runB E σ G ((starFam E σ).flL o (flipped E (V.flip, V.pauli.x)) p)) :=
  sorry

/-- **The logical image of a spacetime stabilizer fixes the runs with Pauli faults** (Lemma
15.7, eq. (15.63), in Heisenberg form): for a spacetime stabilizer `V` of `E` avoiding `Ω` and
a pattern of Pauli faults of the simulation on a fault path with bad locations in `Ω`, the run
in the basis of the decoder is fixed by the logical shift of `V` times its phase at the
decoded configuration. -/
theorem fix_gpM (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    V.mono ((starFam E σ).dCfg (IsLive E) p) *
        (starFam E σ).shCfg (IsLive E) (V.flip, V.pauli.x) (runB E σ G) p = runB E σ G p := by
  obtain ⟨f, o, hf, hη, hl⟩ := exists_lift_gpM E σ hE hσ hV hΦ hG
  have h := BlockFam.shL_eq_lift (starFam_isOk E σ) hf o (flipped E (V.flip, V.pauli.x)) hη p
  exact (congrArg (V.mono ((starFam E σ).dCfg (IsLive E) p) * ·) h).trans (hl p).symm

end QHam
