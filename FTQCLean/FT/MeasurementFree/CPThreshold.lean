/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.CPTransfer

/-!
# The measurement-free form of a circuit under CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1: the
measurement-free form (`QSpec.MFReal`) of a circuit of the memory model, every measurement
replaced by a unitary writing the outcome into a fresh qubit and every classically controlled
correction by a coherently controlled gate, as a noisy circuit; adversarial noise on it is
adversarial noise with the same rates on the circuit with measurements. The threshold theorem of
Section 15.3.1, with the fault-tolerant classical circuits on repetition-encoded bits
(Figures 15.4, 15.5) and faults at every gate and wait, is `MFKit.threshold_gateSet` and
`MFKit.threshold_adaptive`, for every stabilizer code `StabKit.threshold_gateSet_stabCode` and
`StabKit.threshold_adaptive_stabCode`.

## Main definitions

* `QSpec.mfNoisy`: the measurement-free form of a circuit as a noisy circuit.

## Main statements

* `QSpec.mfNoisy_realizedIn_noisyJoint`, `QSpec.exists_advNoise_of_mf`: adversarial noise on the
  measurement-free form is adversarial noise with the same rates on the circuit with
  measurements.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The measurement-free form of a circuit under noise**: no measurement before the end,
block-local CP faults at every location (`QSpec.MFReal`), the qubits and their environments
starting in an arbitrary joint state and the record qubits in `|0⟩`. -/
noncomputable def QSpec.mfNoisy (A : QSpec Q n Out) (h : A.ResetFirst) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := A.MFReal F
  out r := r.out
  ideal := A.circuit.ideal
  isProbDist_out r := r.isProbDist_out
  isProbDist_ideal := A.circuit.isProbDist_ideal
  out_empty r := by
    obtain ⟨r', hr'⟩ := r.exists_joint
    rw [← hr']
    exact (A.noisyJoint h).out_empty r'

/-- **The noise of the measurement-free form is noise from joint initial states** of the circuit
with measurements, with the same fault path (Section 15.3.1). -/
theorem QSpec.mfNoisy_realizedIn_noisyJoint {A : QSpec Q n Out} (h : A.ResetFirst) :
    (A.mfNoisy h).RealizedIn (A.noisyJoint h) :=
  fun _ r => QSpec.MFReal.exists_joint r

/-- **Adversarial noise on the measurement-free form is adversarial noise on the circuit with
measurements**, with the same fault paths, the same rates and the same outcome distribution
(Section 15.3.1). -/
theorem QSpec.exists_advNoise_of_mf {A : QSpec Q n Out} (h : A.ResetFirst) {I : Type}
    [Fintype I] (ν : AdvNoise (A.mfNoisy h) I) :
    ∃ ν' : AdvNoise (A.noisyJoint h) I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  (QSpec.mfNoisy_realizedIn_noisyJoint h).exists_advNoise ν

end MemTower

end HilbertMB
