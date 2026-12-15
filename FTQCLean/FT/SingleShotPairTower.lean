/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSupply
import FTQCLean.FT.Tower.UnencodeSize
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares
import FTQCLean.FT.Tower.CSSPhase
import FTQCLean.FT.Tower.Sched

/-!
# Towers that deliver ancilla pairs

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) performs the logical gates by
teleportation through an ancilla encoded in two blocks of the code, and prepares that ancilla by a
circuit simulated in a concatenated code and then decoded level by level, which leaves "a small
probability of complete failure of the ancilla, plus local stochastic noise" on its physical qubits
(Section 7, line 573). A tower of this kind is described here by four pieces of data and one
quality statement, so that the single-shot engine can take ancilla pairs from any such tower.

## Main definitions

* `FTQCLean.Tower.PairTower`: a circuit with output qubits on two blocks `P ⊕ P`, its tracking
  rule (the Pauli frame of the output read from the records), its unencoding gadget (the bad
  family of the locations that decode each output qubit), the residual error of its output as
  a function of the faults and the ideal record, by default the residual of the circuit, and the
  schedule of its circuit, by default the sequential one.
* `FTQCLean.Tower.PairTower.Quality`: what the tower delivers, modulo a subspace `Sp` of pairs of
  Pauli errors. Outside a failure event of the fault paths, the residual error of the output lies
  in the bad region of the gadget modulo `Sp`; below the threshold `θ` the bad family of every
  output qubit has enumerator at most `c p` at rate `p`, and under local stochastic fault paths of
  rate `p` the failure event has probability at most `φ p`.
* The Steane tower of ancilla pairs and its constants are in
  `FTQCLean/FT/Tower/Steane/WaitTower.lean` (`FTQCLean.Tower.Steane.steanePT`).

## Main statements

* `FTQCLean.Tower.PairTower.Quality.mono`: the quality is monotone in its parameters.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

/-- **A tower that delivers an ancilla pair** on two blocks `P ⊕ P` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): a circuit with its output qubits, the tracking
rule that reads the Pauli frame of the output from the records, the unencoding gadget, which
gives each output qubit a bad family of locations, and the residual error of the output with
faults `F` at the ideal record `s`. The residual is by default that of the circuit; a tower whose
output is measured further may carry another one, the error left on the output after these
measurements. The tower also carries a schedule of its circuit, by default the sequential one. -/
structure PairTower (Out P : Type) where
  /-- The circuit with its output qubits. -/
  out : OutCirc Out (P ⊕ P)
  /-- The tracking rule: the Pauli frame of the output as a function of the records. -/
  fr : (out.circ.Loc → F2) → Symp (P ⊕ P) F2
  /-- The unencoding gadget: the locations and bad family of each output qubit. -/
  gadget : UnencodeGadget out.circ.Loc (P ⊕ P)
  /-- The residual error of the output, with faults `F` at the ideal record `s`: by default the
  residual of the circuit, the error at the output corrected by the frame of the noisy record
  relative to the frame of the ideal record (`OutCirc.residual`). -/
  res : (out.circ.Loc → Symp out.circ.Q F2) → (out.circ.Loc → F2) → Symp (P ⊕ P) F2 :=
    out.residual fr
  /-- The schedule of the circuit (Gottesman `arXiv:1310.2984v3`, l.95: every location takes one
  time step): the time step of every location, by default its position in the order of the
  circuit (`Frag.Sched.seq`). A protocol runs the tower on this schedule. -/
  sched : out.circ.frag.Sched := Frag.Sched.seq _

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **The quality of a tower that delivers an ancilla pair** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449, and Section 7, line 573: a small probability of complete failure of the
ancilla, plus local stochastic noise), modulo a subspace `Sp` of pairs of Pauli errors, for a
failure event `fail` of the fault paths, a threshold `θ`, a constant `c` and a failure bound `φ`:

* outside the failure event, for all faults on the fault path and every ideal record of positive
  probability, the residual error of the output, read as a pair of Pauli errors, lies in the bad
  region of the gadget modulo `Sp`;
* at every rate `0 ≤ p ≤ θ` the bad family of every output qubit has enumerator at most `c p`;
* at every rate `0 ≤ p ≤ θ`, under fault paths with a local stochastic law of rate `p` on a
  finite probability space, the failure event has probability at most `φ p`. -/
structure PairTower.Quality (Z : PairTower Out P)
    (Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)) (fail : Finset Z.out.circ.Loc → Prop)
    [DecidablePred fail] (θ c : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Outside the failure event the residual lies in the bad region modulo `Sp`. -/
  sound : ∀ (Φ : Finset Z.out.circ.Loc) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2),
    Z.out.circ.frag.Adm Φ F → ¬ fail Φ → ∀ s, Z.out.circ.frag.recLaw s ≠ 0 →
      IsSupportedMod (Sp.comap (pairSymp (Q := P)).toLinearMap) (Z.res F s)
        (sympRegion (Z.gadget.region Φ))
  /-- Below the threshold the bad family of every output qubit has enumerator at most `c p`. -/
  enumerator_bad_le : ∀ (o : P ⊕ P) {p : ℝ}, 0 ≤ p → p ≤ θ →
    (Z.gadget.bad o).enumerator (fun _ => p) ≤ c * p
  /-- Below the threshold the failure event of local stochastic fault paths has probability at
  most `φ p`. -/
  fail_le : ∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Φ : Ω → Finset Z.out.circ.Loc}
    {p : ℝ}, (∀ ω, 0 ≤ μ ω) → 0 ≤ p → p ≤ θ → IsLocalStochasticSet μ Φ p →
      ∑ ω with fail (Φ ω), μ ω ≤ φ p

omit [DecidableEq P] in
/-- **The quality is monotone**: it holds for a larger subspace, a smaller threshold, a larger
constant and a larger failure bound on the rates `0 ≤ p ≤ θ'`. -/
theorem PairTower.Quality.mono {Z : PairTower Out P}
    {Sp Sp' : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)} {fail : Finset Z.out.circ.Loc → Prop}
    [DecidablePred fail] {θ θ' c c' : ℝ} {φ φ' : ℝ → ℝ} (h : Z.Quality Sp fail θ c φ)
    (hSp : Sp ≤ Sp') (hθ : θ' ≤ θ) (hc : c ≤ c') (hφ : ∀ p, 0 ≤ p → p ≤ θ' → φ p ≤ φ' p) :
    Z.Quality Sp' fail θ' c' φ' where
  sound Φ F hF hf s hs := by
    obtain ⟨x, hx, hP⟩ := h.sound Φ F hF hf s hs
    exact ⟨x, Submodule.comap_mono hSp hx, hP⟩
  enumerator_bad_le o p hp hpθ :=
    (h.enumerator_bad_le o hp (hpθ.trans hθ)).trans (mul_le_mul_of_nonneg_right hc hp)
  fail_le hμ hp hpθ hΦ := (h.fail_le hμ hp (hpθ.trans hθ) hΦ).trans (hφ _ hp hpθ)

end FTQCLean.Tower
