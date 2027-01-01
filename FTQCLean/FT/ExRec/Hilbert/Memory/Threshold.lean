/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsMeas
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsPrep
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsReadout
import FTQCLean.FT.Threshold.AccuracyTheorem

/-!
# The multi-level threshold for Clifford circuits with measurement and feed-forward

The good rectangles of every location of the Steane compiler `QSpec.compile` are correct: the
Hadamard, `CNOT`, classically controlled Pauli and classically controlled phase locations by
`QSpec.rectsOKAt_of_isUnitary`, the
preparations by `QSpec.rectsOKAt_prep`, the `Z`- and `X`-measurements by `QSpec.rectsOKAt_measZ`
and `QSpec.rectsOKAt_measX`. This removes the hypothesis on the good rectangles from the
multi-level threshold of `FTQCLean.FT.ExRec.Hilbert.Memory.RectsMeas`.

Every statement of this file is about the Steane code (`t = 1`) and the circuits of `QSpec`:
preparations of `|0⟩`, Hadamards, `CNOT`s, `Z`- and `X`-measurements, and Pauli operators and
phase gates `diag(1, i^c)` controlled by any function of the classical memory, without
magic-state injections (`QSpec.NoInj`: one fault in the unprotected encoder of an injection
already changes the outcome, so no `T` gate); faults are block-local
CP maps with persistent environments on every qubit, which may depend on the classical memory
through the selected gate; the classical memory is noiseless (Definition 10.1 item 5); the level
`l` of the tower starts in the `l`-fold encoded input state of the compiler, not in a physically
prepared product state; all locations share one fault rate `p`. These are steps for the family
of Theorem 10.4, which for universal circuits of the basic model is `CRec.threshold_instrument`;
Theorem 14.1 for general codes and gadgets is `HilbertMB.BlockCode.mbSim_correct`.

## Main results

* `QSpec.rectsOK`: Theorem 14.1 for every location of the compiler.
* `QSpec.levelReduces`: Lemma 14.5 and Theorem 14.6, eq. (14.49), one level.
* `toleratesRate_towerSpec`, `statDist_le_towerSpec`: Theorem 10.4 and Theorem 14.7,
  eq. (14.57), for the tower of Steane compilations.
* `toleratesRate_feedTower`: the instance with a measurement controlling a Pauli.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorems 14.1, 14.2, Lemma 14.5, Theorems 14.6, 14.7,
eqs. (14.49), (14.57).
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

/-- **Theorem 14.1 for every location of the Steane compiler** (Gottesman, Theorem 14.1, `t = 1`,
block-local CP faults, without magic-state injections (`NoInj`)): every good rectangle of the
compilation is correct. -/
theorem rectsOK (hA : A.NoInj) : A.RectsOK := by
  refine A.rectsOK_of_mp fun j hj => ?_
  have hI := hA j
  revert hj hI
  cases hk : A.kind j with
  | prep q => exact fun _ _ => A.rectsOKAt_prep j ⟨q, hk⟩
  | measZ q => exact fun _ _ => A.rectsOKAt_measZ j ⟨q, hk⟩
  | measX q => exact fun _ _ => A.rectsOKAt_measX j ⟨q, hk⟩
  | inj _ => exact fun _ h => absurd trivial h
  | had _ => exact fun h _ => h.elim
  | cx _ _ => exact fun h _ => h.elim
  | pauli _ _ => exact fun h _ => h.elim
  | phase _ _ => exact fun h _ => h.elim

/-- **One level of the threshold for the Steane compiler** (Gottesman, Lemma 14.5 and
Theorem 14.6, eq. (14.49), `t = 1`, block-local CP faults seeing the selected gate, without
magic-state injections (`NoInj`)): noise of rate
`q` on the compilation `A.compile` is simulated by noise of rate `C(1363, 2) q²` on `A`. -/
theorem levelReduces [Nonempty Q] [Fintype Out] [DecidableEq Out] (hA : A.NoInj) (I : Type*)
    [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (A.compile.circuit.noisyViewAny A.compile.blk)
      (A.circuit.noisyViewAny A.layout.blk) q ((1363).choose (1 + 1) * q ^ (1 + 1)) :=
  (A.cmLevelV (A.rectsOK hA)).levelReduces (fun j => A.card_exRec_le j _) I hq

/-- The compilation has at most `459` times as many locations as the circuit. -/
theorem nc_add_two_le : A.nc + 2 ≤ 459 * (n + 2) := by
  have h2 := A.two_le_total
  have hs : A.total ≤ (n + 2) * 459 := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (n + 2)))
      (fun j => (A.kind j).len) 459 fun j _ => QK.len_le _
    simpa [total] using this
  unfold nc
  omega

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 10.4 for the tower of Steane compilations** (Gottesman, Theorem 10.4 with
Theorems 14.6, 14.7, `t = 1`): the tower `towerSpec A` of a circuit of preparations, Hadamards,
`CNOT`s, measurements and classically controlled Paulis and phase gates, without magic-state
injections (`NoInj`), with verified preparations and EC gadgets on every link, under block-local
CP faults seeing the selected gate and a noiseless classical memory, tolerates every rate below
`thresholdRate (C(1363, 2)) 1`. -/
theorem toleratesRate_towerSpec [Nonempty Q] (A : QSpec Q n Out) (hA : A.NoInj) (I : Type)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p :=
  toleratesRate_towerSpec_of A (fun k => (towerSpec A k).2.rectsOK (noInj_towerSpec hA k)) I
    hp0 hp

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 14.7, eq. (14.57),
`t = 1`, block-local CP faults, without magic-state injections (`NoInj`), the level `l`
starting in the encoded input state). -/
theorem statDist_le_towerSpec [Nonempty Q] (A : QSpec Q n Out) (hA : A.NoInj) {I : Type}
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate ((1363).choose 2) 1) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out A.circuit.ideal ≤ (n + 2 : ℕ) * (thresholdRate ((1363).choose 2) 1 *
      (p / thresholdRate ((1363).choose 2) 1) ^ ((1 + 1) ^ l)) :=
  statDist_le_towerSpec_of A (fun k => (towerSpec A k).2.rectsOK (noInj_towerSpec hA k)) hp0 hp
    l ν hν

/-- **The instance with measurement and feed-forward**: the tower of compilations of the
measurement-controlled Pauli `feedQ` tolerates every rate below `thresholdRate (C(1363, 2)) 1`
(Gottesman, Theorem 10.4, `t = 1`, block-local CP faults). -/
theorem toleratesRate_feedTower (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (feedTower k).2.circuit.noisyViewAny (feedTower k).2.layout.blk) p :=
  toleratesRate_towerSpec feedQ noInj_feedQ I hp0 hp

end MemTower

end HilbertMB
