/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157DevFresh
import FTQCLean.FT.Hamiltonian.Uniform157Prepared

/-!
# Lemma 15.7: the decoded deviation of a run with Pauli faults

The frame of a pattern of Pauli faults of one level of the Steane simulation on a fault path,
in the basis of the \*-decoder, moves a configuration of the ideal run to a configuration whose
decoded configuration deviates by the frame of a pattern of Pauli faults of `E`: trivial at the
good locations, on the qubits of the location at the bad ones. The decoded frame estimates of
the blocks deviate by the sign bits of that frame. This is Lemma 14.5 at one level, on frames:
a good rectangle simulates its location, and the tracking decoder absorbs the frame of the
faults of a good rectangle.

**Local fix (first preparations in the basis `X`):** the decoded configuration deviates by the
frame of such a pattern only up to flips of the cells of the first preparations of qubits in
the basis `X` (`QHam.IsFreshX`). The data block of such a qubit is `|0000000⟩`, which is no
codeword in the basis `X`, so its decoded value in that basis is not protected: one fault in
a good rectangle may flip it. A flip of such a cell is no Pauli fault of `E` trivial at the
location, but no spacetime stabilizer of `E` reads the cell (`QHam.Stab.mono_add_freshX`), so
the deviation is harmless for Lemma 15.7.

## Main statements

* `QHam.exists_dev`: the decoded deviation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_devfact size=L route=E.fixC.prog = E.prog (fixC_prog_of_prepFirstS), so every wait of E acts on a prepared qubit; the frame of the faults of the simulation with waits is the frame of faults of sft at the attributed locations (wattr); the classical simulation of the frames (exists_run_s with the invariants Inv, JInv of PhaseStep) gives the faults of E at the bad locations and trivial faults (a flip with its sign, a stabilizer of the location) at the good ones; the estimates at the blocks by starFam_dec_self and starFam_dec_other; the flips δ at the first preparations in the basis X (IsFreshX), whose word |0000000⟩ read in the basis X is no codeword
/-- **The decoded deviation** (Lemma 14.5 at one level, on frames): for a pattern of Pauli
faults of the simulation on a fault path whose bad locations are in `Ω` and a configuration `p`
of the ideal run in the basis of the decoder, there is a pattern of Pauli faults of `E`,
trivial outside `Ω` and on the qubits of the location in `Ω`, such that the decoded
configuration of `p` moved by the frame of the faults is the decoded configuration of `p` moved
by the frame of the pattern and by flips `δ` of cells of first preparations in the basis `X`,
and the decoded frame estimates move by its sign bits. Every location of `E`, waits included,
acts on prepared qubits (`hW`).

**Local fix (first preparations in the basis `X`):** the flips `δ`; see the module
docstring. -/
theorem exists_dev (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {G : (ftW E σ).L → GFault (ftW E σ).Q} (hG : GSupp (ftW E σ) Φ G)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    ∃ (G' : E.L → GFault E.Q) (δ : E.L → Bool),
      (∀ x ∈ E.prog, (x.1 ∉ Ω → IsTrivF (idealK E x) (G' x.1)) ∧
        (x.1 ∈ Ω → (G' x.1).xb ∈ supF (opSupp x.2) ∧ (G' x.1).zb ∈ supF (opSupp x.2) ∧
          (G' x.1).xa ∈ supF (opSupp x.2) ∧ (G' x.1).za ∈ supF (opSupp x.2))) ∧
      (∀ l, δ l = true → IsFreshX E l) ∧
      (starFam E σ).dCfg (IsLive E) ((bfr E σ G).sh p) =
        (gfr E G').sh ((starFam E σ).dCfg (IsLive E) p) + (δ, 0) ∧
      ∀ i, dec ((starFam E σ).e i ((bfr E σ G).sh p) + (bfr E σ G).word E σ i) =
        xor (dec ((starFam E σ).e i p)) ((gfr E G').sBit i) := by
  sorry

end QHam
