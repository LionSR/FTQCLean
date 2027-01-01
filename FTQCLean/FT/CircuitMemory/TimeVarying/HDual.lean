/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.Multi
import FTQCLean.FT.CircuitMemory.HDual

/-!
# Hadamard duality for time-varying extraction

The time-varying extraction circuit consists of `Z`-type instructions only, so its Hadamard dual
(`FlatCircuit.hc`: every preparation, `CNOT` and measurement conjugated by Hadamards on all
qubits) has the same detector error model (`FlatCircuit.dem_hc`) and inherits determinism from
the dual input state. The dual circuit measures the `X`-type versions of the `Z`-checks (and vice
versa) and reads out the data in the `X` basis: the threshold bound of the `Z`-type circuit
becomes one for the `X`-type circuit with the same constants
(`FT/CircuitMemory/TimeVarying/BornError.lean`).

## Main results

* `TVExtraction.dem_circHT`: the dual circuit has the detector error model of the original.
-/

open Finset Matrix FlatCircuit CSSExtraction Symp

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

variable (S) in
/-- The **Hadamard-dual time-varying extraction circuit**. -/
noncomputable abbrev circHT : FlatCircuit (Qb V S.sh T) := hc (circT S)

variable (S) in
/-- The detectors of the dual circuit: the same parities of the same measurements. -/
noncomputable abbrev detectorsHTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DetectorData (circHT S) (Fin (T + 2) × Fin S.sh.nZ) O :=
  hDet (detectorsTM S E W)

variable (S) in
/-- The fault model of the dual circuit: dual faults at the same locations. -/
noncomputable abbrev faultModelHT : FaultModel (circHT S) := hFault (faultModelT S)

variable {O : Type} [Fintype O]

/-- **The dual circuit has the detector error model of the original.** -/
theorem dem_circHT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    dem (circHT S) (detectorsHTM S E W) (faultModelHT S) = memDemTM S E W :=
  dem_hc isZInstr_circT _ _

theorem measHermitian_circHT : MeasHermitian (circHT S) :=
  measHermitian_hc _ fun m => by
    rcases measPauli_cases m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
    · rw [hP, Pauli.hdual_X]; exact Pauli.isHermitian_Z _
    · rw [measPauli_mIdx, Pauli.hdual_Z]; exact Pauli.isHermitian_X _

end TVExtraction
