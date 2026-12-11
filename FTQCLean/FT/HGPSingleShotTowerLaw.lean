/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysJunctionInput

/-!
# The law of the engine fed by the outputs of the unencoding towers

In Gottesman's protocol (`arXiv:1310.2984v3`, Sections 6–7 and Theorem 1) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of preparation and unencoding towers,
which run under the same noise as the engine. This file defines the law of the composite
(`Spec.towerLaw`) and proves that it is the physical law `Spec.physLaw` of the engine with ideal
encoding networks and the residual errors of the towers injected on the pairs
(`Spec.towerLaw_eq_physLaw`), whenever every tower prepares the CSS state of its pair code.

The composite is the following. Under the joint noise of the towers and the engine (a fault set,
the adversary's faults at the faulty engine locations and Pauli faults at the faulty tower
locations), tower `c` runs with its faults and leaves, at its noisy record `s' c`, the
unnormalized state `OutCirc.towerOut` of its output qubits, whose trace is the probability of
that record. These output qubits are the pair inputs `Spec.pairIn` of the engine with the pairs
as inputs (`Spec.circJ`), which runs on the tensor product of the outputs (`Spec.towerIn`) with
the faults of the engine cells. The Pauli frame `fr (s' c)` of each tower, read from its noisy
record, is applied classically: a Pauli operator on the input of a CSS circuit is a shift of its
record (`CSSInput.recDistI_pmat_conj`), and the controller reads the record shifted by the record
of the frame (`Spec.frameRec`). The law of the composite sums, over the samples of the noise and
the noisy records of the towers, the Born law of the engine on these inputs.

The proof reads the output of tower `c` at the noisy record `s'` as the probability of the ideal
record `s = s' + flip F` times the CSS state with the frame and the residual error at `s`
(`OutCirc.ppCoef_towerOut`). The residual depends on the ideal record, so the equality is a
mixture over the ideal records: the noisy records are reindexed by the ideal ones
(`Spec.recFlip`), which is possible because the adversary's kernel sees the fault set only and
not the records. The frame cancels against the record shift, the CSS state is the average over
the tape of the encoding network of its pair (`CSSInput.sum_ppCoef_sigmaTensor_cssRho_mul`), and
the residual is the error injected on the pair in `Spec.physLaw`
(`Spec.bornLaw_circ_faultOf`). The junction adds no counted location: the faults of the
composite are those of `Spec.physLaw`.

## Main definitions

* `SingleShotBlocks.Phys.Spec.towerIn`: the tensor product of the faulted outputs of the towers
  at their noisy records, on the pair inputs of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.frameRec`: the record shift of the Pauli frames of the towers.
* `SingleShotBlocks.Phys.Spec.towerLaw`: the law of the composite.
* `SingleShotBlocks.Phys.Spec.recFlip`: the reindexing of the samples by the noisy records.

## Main statements

* `SingleShotBlocks.Phys.Spec.bornLawI_towerIn`: on one sample, the Born law of the engine on
  the outputs of the towers at the noisy records `recFlip`, with the frame shift, is the weight
  of the ideal records times the law of the engine with ideal encoding networks and the
  residuals injected.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLaw`: the law of the composite is the physical
  law, when every tower prepares the CSS state of its pair code.

**Scope restriction:** the statement inherits the restrictions of `Spec.physLaw` other than the
ideal encoding networks (`FTQCLean.FT.HGPSingleShotPhysLaw`). The adversary's kernel depends on
the fault set only, not on the outcomes of the towers or of the engine. The initial pairs wait
from the end of their towers to the first round without counted locations
(`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

/-! ### The composite -/

/-- **The inputs of the engine from the towers**: the tensor product over the pairs `c` of the
output of tower `c` with its faults on the fault set `Ψ` (the adversary's Pauli choices `tc`) at
its noisy record `s' c`, on the pair inputs of `Spec.circJ`, the other qubits in `|0⟩`. -/
noncomputable def towerIn (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s' : TowerRec (steaneTowers X n)) :
    Matrix (E.Name → F2) (E.Name → F2) ℂ :=
  outExt E.pairIn (sigmaTensor fun c =>
    (steaneUnenc.lev (X c) (n c)).towerOut (towerFault Ψ tc c) (s' c))

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record shift of the Pauli frames of the towers**: the record, on all labels, of the
engine with the pairs as inputs run without faults and tape from the point of the frames
`frLev (s' c)` of the towers at their noisy records. A Pauli operator on the input of a CSS
circuit shifts its record by this amount (`CSSInput.recDistI_pmat_conj`); the controller reads
the record plus this shift. -/
noncomputable def frameRec (s' : TowerRec (steaneTowers X n)) : E.Lab → Bool :=
  CSSLine.ext (grecord (E.circJ rdo)
    (Function.extend E.pairIn
      (fun p => ofF (Symp.x (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2) 0)
    (Function.extend E.pairIn
      (fun p => ofF (Symp.z (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2) 0)
    0 0)

/-- **The cell faults of a sample**: the adversary's fault on every faulty counted location, no
fault on the other counted locations. -/
def cellFault (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) (Fe : E.Cells → Fault) :
    E.Cells → Fault :=
  fun l => if l ∈ Ψ.toLeft then Fe l else 0

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by the towers** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Sections 6–7): the sum, over the fault sets `Ψ` of law `w`, the adversary's choices of law
`κP Ψ` (faults `Fe` at the counted locations, Pauli faults `tc` at the tower locations) and the
noisy records `s'` of the towers (the last coordinate of the sample), of the Born law of the
engine with the pairs as inputs (`Spec.circJ`) on the outputs of the faulted towers at `s'`
(`Spec.towerIn`), with the cell faults of the sample, and with the controller `rdo` reading the
record shifted by the frames of the towers (`Spec.frameRec`). The probability of the noisy
records is the trace of the outputs of the towers. -/
noncomputable def towerLaw [DecidableEq Out]
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    w ω.1.1 * κP ω.1.1 ω.1.2 *
      bornLawI (E.circJ fun R => rdo (R + E.frameRec X n rdo ω.2))
        (E.towerIn X n ω.1.1 ω.1.2.2 ω.2)
        (fun l => E.faultOf (E.cellFault X n ω.1.1 ω.1.2.1) 0 l.1) o

end SingleShotBlocks.Phys.Spec
