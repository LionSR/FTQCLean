/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.SeveralFlags

/-!
# Two interleaved flags: a `2`-flag gadget for checks of weight five and six

The two-ancilla circuit of Chao and Reichardt is not a `2`-flag gadget for five or more gates
(`FTQCLean.FT.Flag.Schedules.WeightFive`). With two flag qubits it is, for five and six gates: the
syndrome ancilla controls the gates `0, …, w - 1`; flag `0` is the target of `CNOT`s from the
syndrome ancilla after gates `0` and `w - 3`, flag `1` after gates `1` and `w - 2` (the two flags
interleave). A computer search over all placements of two flags around six gates (not part of
the proof) finds this schedule as the only one that works.

## The model

The circuit is the flag schedule `twoFlagSched w` (`FTQCLean.FT.Flag.Schedules.SeveralFlags`) with
two flags and four flag gates, so its faults, its hook patterns, its flags and its gadget are those
of a schedule. `FlagCircuit.twoFlagGadget` is the resulting flag gadget, with flag values
`Fin 2 → F2`.

## Main statements

* `PauliFrame.twoFlagSched_core`: the finite core for two faults, checked by `decide` for five
  and six gates.
* `PauliFrame.FlagCircuit.twoFlagGadget_isTFlag`: for five or six gates the circuit with two
  interleaved flags is a `2`-flag gadget, with the exact data errors of the flagged faults as
  flagged errors (`FlagCircuit.twoFlagErrors`).

Source: flag circuits with several flag qubits for `t ≥ 2`: C. Chamberland, M. E. Beverland,
*Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-- **Two interleaved flags**: the flag gates sit after gates `0`, `1`, `w - 3`, `w - 2`; flag `0`
has the flag gates `0, 2` and flag `1` the flag gates `1, 3`. -/
def twoFlagSched (w : ℕ) : FlagSchedule w 2 4 where
  slot := ![0, 1, w - 3, w - 2]
  fl := ![0, 1, 0, 1]
  openS := ![0, 1]
  closeS := ![w - 3, w - 2]
  openC := ![0, 1]
  closeC := ![2, 3]

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **Combinatorial core** for two faults on five or six gates with two interleaved flags. -/
theorem twoFlagSched_core {w : ℕ} (hw : w = 5 ∨ w = 6) : (twoFlagSched w).Core 2 := by
  unfold FlagSchedule.Core FlagSchedule.CoreAt
  rcases hw with rfl | rfl <;> decide +kernel

/-- The faults of one measurement with two interleaved flags. -/
abbrev TwoFlagFaults (w : ℕ) : Type := SchedFaults w 2 4

namespace TwoFlagFaults

variable {w : ℕ}

/-- The two flag outcomes relative to the ideal ones. -/
abbrev flag (φ : TwoFlagFaults w) : Fin 2 → F2 := FlagCircuit.schedFlag (twoFlagSched w) φ

/-- The hook pattern: gate `j` copies its Pauli to the data once for every `X` fault on the
syndrome ancilla before it. -/
abbrev hookPat (φ : TwoFlagFaults w) : Fin w → F2 := FlagCircuit.schedHook (twoFlagSched w) φ

end TwoFlagFaults

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- The measurement with two interleaved flags as a flag gadget: the syndrome ancilla controls
the gates `0, …, w - 1`; flag `0` is the target of `CNOT`s after gates `0` and `w - 3`, flag `1`
after gates `1` and `w - 2`. -/
abbrev twoFlagGadget : FlagGadget ι (TwoFlagFaults w) (Fin 2 → F2) :=
  C.schedGadget (twoFlagSched w)

/-- The data errors left by the faults with `v` faulty locations and flags `c`. -/
abbrev twoFlagErrors : (Fin 2 → F2) → ℕ → Set (Symp ι F2) :=
  C.schedErrors (twoFlagSched w)

/-- **Two interleaved flags make a `2`-flag gadget for five or six gates.** -/
theorem twoFlagGadget_isTFlag (hw : w = 5 ∨ w = 6) :
    C.twoFlagGadget.IsTFlag C.pauli 2 C.twoFlagErrors :=
  C.schedGadget_isTFlag _ (twoFlagSched_core hw)

end FlagCircuit

end PauliFrame
