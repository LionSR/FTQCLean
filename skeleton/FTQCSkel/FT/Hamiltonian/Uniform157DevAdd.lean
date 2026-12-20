/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157LiftX
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: the \*-decoder is additive on the configurations of the ideal run

A frame `W` of one level of the Steane simulation moves a configuration `p` of the ideal run
to `W.sh p`. The decoded configuration of `W.sh p` is that of `p` plus that of `W.sh 0`, up to
the cells of the first preparations of qubits in the basis `X`, and the frame estimates of
the blocks at `W.sh p` are those at `W.sh 0`. The records of the ideal run have trivial
syndromes and comparisons, so the tracking decoder estimates nothing from them and decodes
their sum with any record additively; the data blocks of the ideal run and the preparation
blocks of the preparations other than first preparations in the basis `X` are codewords.

**Local fix (first preparations in the basis `X`):** the data block of a first preparation in
the basis `X` holds `|0000000⟩`, whose cells in the basis `X` form no codeword, so the
decoding of the sum is not additive there (`QHam.IsFreshX`). The deviation is carried by the
flips `δ`; see the module docstring of `FTQCSkel.FT.Hamiltonian.Uniform157DevFact`.

## Main statements

* `QHam.recS_sh`: the record read from `W.sh p` is the sum of the records.
* `QHam.trk_sh`: the trackers at `W.sh p` estimate what they estimate at `W.sh 0`, and the
  decoded record is additive.
* `QHam.syn_prepWord_of_not_isFreshX`: the preparation block of a preparation of `E` other
  than a first preparation in the basis `X` is a codeword in the ideal run.
* `QHam.dCfg_sh_add`: the decoded configuration is additive up to such flips.
* `QHam.starFam_e_sh`: the frame estimates at `W.sh p` are those at `W.sh 0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ld_add size=S route=regRec is a fold of cell updates, additive in the cells
/-- **The record read from a shifted configuration is the sum of the records.** -/
theorem recS_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    recS E σ (W.sh p) = recS E σ p + recS E σ (W.sh 0) := by
  sorry

-- SKEL unit=g15.ld_add size=M route=goodRec_recS, then TrRel through trStepS
/-- **The trackers on a record of the ideal run plus any record**: the frame estimates are
those of the other record, and the decoded record is the sum of the decoded records. -/
theorem trk_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    (∀ l, (trkBefore E σ l (W.sh p)).1.est = (trkBefore E σ l (W.sh 0)).1.est ∧
      (trkBefore E σ l (W.sh p)).2.est = (trkBefore E σ l (W.sh 0)).2.est) ∧
    (trkEnd E σ (W.sh p)).1.est = (trkEnd E σ (W.sh 0)).1.est ∧
    (trkEnd E σ (W.sh p)).2.est = (trkEnd E σ (W.sh 0)).2.est ∧
    ∀ l, decP E σ (W.sh p) l = decP E σ p l + decP E σ (W.sh 0) l := by
  sorry

-- SKEL unit=g15.ld_add size=M route=syn_prepWord, sign-bit hypothesis replaced by not IsFreshX
/-- **The preparation block of a preparation is a codeword in the ideal run**, unless the
preparation is a first preparation in the basis `X`. -/
theorem syn_prepWord_of_not_isFreshX (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runB0 E σ p ≠ 0) {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.prog)
    (hf : ¬ IsFreshX E l) : syn (prepWord E σ l p) = 0 := by
  sorry

-- SKEL unit=g15.ld_add size=M route=cases on opOf l: trk_sh, syn_dataWord, dec_add_of_syn
/-- **The decoded configuration is additive on the ideal run**, up to flips of the cells of
first preparations in the basis `X`. -/
theorem dCfg_sh_add (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) :
    ∃ δ : E.L → Bool, (∀ l, δ l = true → IsFreshX E l) ∧
      (starFam E σ).dCfg (IsLive E) (W.sh p) =
        (starFam E σ).dCfg (IsLive E) p + (starFam E σ).dCfg (IsLive E) (W.sh 0) + (δ, 0) := by
  sorry

-- SKEL unit=g15.ld_add size=S route=trk_sh at the preparations and at the end
/-- **The frame estimates of the blocks are those of the frame alone.** -/
theorem starFam_e_sh (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : runB0 E σ p ≠ 0)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (i : {l : E.L // IsLive E l} ⊕ E.Q) :
    (starFam E σ).e i (W.sh p) = (starFam E σ).e i (W.sh 0) := by
  sorry

end QHam
