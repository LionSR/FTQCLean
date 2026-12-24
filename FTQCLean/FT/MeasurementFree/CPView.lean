/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.CPThreshold
import FTQCLean.FT.Universal.JointView

/-!
# Measurement-free realizations as realizations with noiseless classical memory

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1: in the
measurement-free form of a circuit every measurement is a unitary onto a fresh record qubit. Its
realizations with block-local CP faults, from an arbitrary joint state of the qubits and their
environments (`QSpec.MFReal`), are realizations `CMCircuit.ViewRealization` of the circuit with
measurements: `QSpec.MFReal.toView` gives the locations, and the initial state is the output of
the loading location of `CMCircuit.load`. For a circuit that resets every qubit before using it
they are block-local realizations of the circuit itself.

## Main statements

* `QSpec.MFReal.exists_view`, `QSpec.MFReal.forall_of_forall_view`: a measurement-free realization
  is a block-local realization of the loaded circuit, confined to the loading location and to the
  same fault path.
* `QSpec.mfNoisy_realizedAlong`, `QSpec.mfNoisy_realizedIn`: the noise of the measurement-free
  form is block-local noise of the loaded circuit, and of the circuit itself.
* `QSpec.mfNoisy_statDist_le`: an accuracy bound for the circuit with measurements is one for its
  measurement-free form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3, 14.1.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {A : QSpec Q n Out}

namespace QSpec.MFReal

variable {F : Finset (Fin (n + 2))}

/-- **A measurement-free realization is a block-local realization of the loaded circuit with
measurements**, confined to the loading location and to the same fault path. -/
theorem exists_view (r : A.MFReal F) :
    ∃ r' : A.circuit.load.AnyViewRealization (CMCircuit.loadBlk A.layout.blk)
        (CMCircuit.loadPath F), r'.real.toViewRealization.out = r.out := by
  obtain ⟨r', hr'⟩ := r.exists_joint
  obtain ⟨r'', hr''⟩ := r'.exists_view
  exact ⟨r'', hr''.trans hr'⟩

/-- **A statement about the outcome distributions of the block-local realizations of the loaded
circuit holds for the measurement-free realizations.** -/
theorem forall_of_forall_view {p : (Out → ℝ) → Prop}
    (h : ∀ r : A.circuit.load.AnyViewRealization (CMCircuit.loadBlk A.layout.blk)
      (CMCircuit.loadPath F), p r.real.toViewRealization.out) (r : A.MFReal F) : p r.out := by
  obtain ⟨r', hr'⟩ := r.exists_view
  exact hr' ▸ h r'

end QSpec.MFReal

variable [Fintype Out]

/-- The noise of the measurement-free form is noise from joint initial states. -/
theorem QSpec.mfNoisy_realizedIn_noisyJoint (h : A.ResetFirst) :
    (A.mfNoisy h).RealizedIn (A.noisyJoint h) :=
  fun _ r => QSpec.MFReal.exists_joint r

/-- **The noise of the measurement-free form is block-local noise of the loaded circuit with
measurements**: the faults are those of the circuit and the loading location. -/
theorem QSpec.mfNoisy_realizedAlong (h : A.ResetFirst) :
    (A.mfNoisy h).RealizedAlong
      (A.circuit.load.noisyViewAny (CMCircuit.loadBlk A.layout.blk)) (Fin.succEmb (n + 2)) {0} :=
  (QSpec.mfNoisy_realizedIn_noisyJoint h).trans_realizedAlong (QSpec.noisyJoint_realizedAlong h)

/-- **The noise of the measurement-free form of a circuit that resets first is block-local noise
of the circuit with measurements**, with the same fault path. -/
theorem QSpec.mfNoisy_realizedIn (h : A.ResetFirst) :
    (A.mfNoisy h).RealizedIn (A.circuit.noisyViewAny A.layout.blk) :=
  (QSpec.mfNoisy_realizedIn_noisyJoint h).trans (QSpec.noisyJoint_realizedIn h)

/-- **An accuracy bound for a circuit with measurements is one for its measurement-free form**, at
the same rate. -/
theorem QSpec.mfNoisy_statDist_le (h : A.ResetFirst) {I : Type} [Fintype I] {D : Out → ℝ}
    {p ε : ℝ} (h' : ∀ ν' : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I,
      (∀ L, ν'.rate L ≤ p) → statDist ν'.out D ≤ ε)
    (ν : AdvNoise (A.mfNoisy h) I) (hν : ∀ L, ν.rate L ≤ p) : statDist ν.out D ≤ ε :=
  (QSpec.mfNoisy_realizedIn h).statDist_le h' ν hν

end MemTower

end HilbertMB
