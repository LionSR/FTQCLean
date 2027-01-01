/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PublishedCircuit
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PulseDetectors

/-!
# The detectors of the published neutral-atom circuits are deterministic

For the circuits of `2506.20661` for repeated error correction, with distance `5` and with distance
`3` in each of the four quadrants of the array, and for both logical bases, all detectors and the
logical observable are deterministic. This file proves it, and it gives the values of the detectors
and of the observable without errors. Many of these values are one, since the pulses change signs. A
decoder for the measured data has to compare the outcomes with these values.

The probabilities of the outcomes follow the Born rule. All atoms start in `|0⟩`. Atom loss is not
part of this model.

Source: `2506.20661`, Methods and Extended Data Fig. 6.

## Main definitions

* `NeutralAtom.AtomSet.circuit`, `NeutralAtom.AtomSet.detectorData`: the circuit and its detectors.
* `NeutralAtom.AtomSet.values`: the values without errors, as the bits of a number.
* `NeutralAtom.AtomSet.ones`: the detectors with the value one without errors.

## Main results

* `NeutralAtom.isStateDeterministic`: **all detectors and the logical observable of the published
  circuits are deterministic**.
* `NeutralAtom.cleanDetObsProb`: without errors the outcomes have the values
  `NeutralAtom.AtomSet.values` with probability one.
* `NeutralAtom.noisyDetObsProb`: the distribution of the outcomes for every model of Pauli faults.
* `NeutralAtom.testBit_values`: the values without errors, as an explicit list.
-/

open Matrix FlatCircuit PulseOp FTQCLean.Cert

namespace NeutralAtom

variable (A : AtomSet) (b : LogicalBasis)

namespace AtomSet

/-- The published circuit as a circuit of Clifford gates and measurements. -/
def circuit : FlatCircuit (Fin A.numQubits) := toCircuit A.numQubits (A.ops b)

/-- The detectors and the logical observable of the published circuit, as parity matrices. -/
def detectorData : DetectorData (A.circuit b) (Fin (A.detectors b).length) Unit :=
  PulseOp.detectorData A.numQubits (A.ops b) (A.detectors b) (A.observable b)

/-- The values of the detectors and of the observable without errors. The bit `k` is the value of
the detector `k`, and the bit after the last detector is the value of the observable. -/
def values : ℕ := (startRows A.numQubits (A.ops b) (A.detectors b) (A.observable b)).sign

/-- The detectors with the value one without errors. The number after the last detector stands for
the logical observable. -/
def ones : AtomSet → LogicalBasis → List ℕ
  | full, .X =>
    [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 29, 32, 33, 36, 37, 42, 43, 52,
      53, 58, 59, 60, 61, 62, 64, 67, 68, 71, 77, 80, 81, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95,
      96]
  | full, .Z =>
    [3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 19, 20, 23, 29, 32, 33, 36, 37, 42, 43, 52, 53, 58, 59, 60,
      61, 62, 64, 67, 68, 71, 77, 80, 81, 87, 88, 89, 90, 92, 93]
  | quadrant false false, .X =>
    [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 15, 16, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32]
  | quadrant false false, .Z =>
    [2, 4, 5, 7, 8, 10, 11, 12, 15, 16, 19, 20, 21, 23, 24, 26, 27, 30]
  | quadrant false true, .X =>
    [0, 3, 4, 5, 9, 10, 11, 12, 15, 16, 19, 20, 21, 25, 26, 27, 28, 31, 32]
  | quadrant false true, .Z =>
    [1, 2, 4, 5, 9, 10, 11, 12, 15, 16, 19, 20, 21, 25, 26, 27, 29, 30]
  | quadrant true false, .X =>
    [0, 1, 2, 3, 7, 8, 10, 12, 15, 16, 19, 23, 24, 26, 28, 29, 30, 31, 32]
  | quadrant true false, .Z =>
    [2, 7, 8, 10, 12, 15, 16, 19, 23, 24, 26, 30]
  | quadrant true true, .X =>
    [0, 3, 9, 10, 12, 15, 16, 19, 25, 26, 28, 31, 32]
  | quadrant true true, .Z =>
    [1, 2, 9, 10, 12, 15, 16, 19, 25, 26, 29, 30]

end AtomSet

/-- The check of all detectors and of the observable is successful for all published circuits. -/
theorem check_ops : check A.numQubits (A.ops b) (A.detectors b) (A.observable b) (A.values b) := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel

/-- **All detectors and the logical observable of the published circuits are deterministic**, for
distance `5` and for the four quadrants with distance `3`, in both logical bases. -/
theorem isStateDeterministic :
    (A.detectorData b).IsStateDeterministic (zeroState A.numQubits) :=
  isStateDeterministic_of_check (check_ops A b)

/-- **The outcomes of the published circuits without errors.** If all atoms start in `|0⟩`, then
with probability one the detectors and the logical observable have the values
`NeutralAtom.AtomSet.values`. -/
theorem cleanDetObsProb (x : (Fin (A.detectors b).length → F2) × (Unit → F2)) :
    FlatCircuit.cleanDetObsProb (A.circuit b) (A.detectorData b)
        (Matrix.vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))) x =
      if x = (detValues (A.detectors b) (A.values b), obsValue (A.detectors b) (A.values b)) then 1
      else 0 :=
  cleanDetObsProb_of_check (check_ops A b) single_mem_zeroState.1 single_mem_zeroState.2 x

/-- **The distribution of the outcomes with errors.** For every model of Pauli faults and flips of
measured outcomes, and every probability distribution `ν` of the faults, the detectors and the
observable have the values without errors, changed by the columns of the detector error model. -/
theorem noisyDetObsProb (Λ : FaultModel (A.circuit b)) (ν : (Λ.Mech → F2) → ℝ)
    (d : Fin (A.detectors b).length → F2) (o : Unit → F2) :
    FlatCircuit.noisyDetObsProb (A.circuit b) (A.detectorData b) Λ ν
        (Matrix.vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))) (d, o) =
      ∑ f ∈ Finset.univ.filter (fun f =>
        (detValues (A.detectors b) (A.values b) + (dem _ (A.detectorData b) Λ).H *ᵥ f,
          obsValue (A.detectors b) (A.values b) + (dem _ (A.detectorData b) Λ).L *ᵥ f) =
            (d, o)), ν f :=
  noisyDetObsProb_of_check (check_ops A b) Λ ν single_mem_zeroState.1 single_mem_zeroState.2 d o

/-- **The values of the detectors and of the observable without errors, explicitly.** For example,
the logical observable of the published circuit file has the value one. -/
theorem testBit_values :
    ∀ k < (A.detectors b).length + 1, (A.values b).testBit k = (A.ones b).contains k := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel

end NeutralAtom
