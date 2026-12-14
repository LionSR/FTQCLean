/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.PackedCircuit

/-!
# Circuit-level fault distance of the distance-3 rotated surface code

The memory experiment of the `[[9, 1, 3]]` rotated surface code: three rounds of syndrome
extraction with one ancilla per check (Hadamard, four or two CNOTs, Hadamard, measurement for an
`X` check; CNOTs and measurement for a `Z` check), then a measurement of every data qubit in the
`Z` basis. The ancillas are not reset: a round compares each ancilla with its value two rounds
before. The observable is the logical `Z` on the top row.

The fault model is the circuit-level model: every nontrivial one-qubit Pauli on every qubit at the
start of each round and before the final measurements, every nontrivial one-qubit Pauli after each
Hadamard, every nontrivial two-qubit Pauli after each CNOT, and a flip of every measurement outcome:
`1389` fault mechanisms against `24` detectors.

The fault distance depends on the order of the CNOTs of the `X` checks. A fault on the ancilla
between the second and the third CNOT spreads to the last two data qubits of the check (a hook
error). When these two qubits lie in a row (`hookSafeOrder`), the hook error is orthogonal to the
logical `X` operators and the fault distance is the distance `3` of the code
(`faultMinWt_hookSafe`). When they lie in a column (`hookOrder`), the hook error is half of a
logical `X` and two faults are enough (`faultMinWt_hook`).

Both distances are proved in the kernel: the packed Detector Error Model is computed from the
circuit (`FTQCLean.Cert.Packed`) and checked by `checkDistLower` and `checkUpperBound`.

## Main statements

* `faultMinWt_hookSafe`: the hook-safe order has fault distance `3`.
* `faultMinWt_hook`: the column order has fault distance `2`.
-/

namespace FTQCLean.Cert.RotatedSurfaceCircuit

open Packed

/-- A check of the rotated surface code: its type, its ancilla and its data qubits in the slots
north-west, north-east, south-west and south-east. -/
structure Check where
  /-- Whether the check is of `X` type. -/
  isX : Bool
  /-- The ancilla qubit. -/
  anc : ℕ
  /-- The data qubits in the slots `NW`, `NE`, `SW`, `SE`. -/
  slots : List (Option ℕ)

/-- The checks of the `[[9, 1, 3]]` rotated surface code on data qubits `3 r + c`, with ancillas
`9, …, 16`: `X` checks first, then `Z` checks. -/
def checks : List Check :=
  [⟨true, 9, [none, none, some 1, some 2]⟩, ⟨true, 11, [some 0, some 1, some 3, some 4]⟩,
    ⟨true, 14, [some 4, some 5, some 7, some 8]⟩, ⟨true, 16, [some 6, some 7, none, none]⟩,
    ⟨false, 10, [none, some 0, none, some 3]⟩, ⟨false, 12, [some 1, some 2, some 4, some 5]⟩,
    ⟨false, 13, [some 3, some 4, some 6, some 7]⟩, ⟨false, 15, [some 5, none, some 8, none]⟩]

/-- The number of qubits: `9` data qubits and `8` ancillas. -/
def numQubits : ℕ := 17

/-- The data qubits of a check in the CNOT order `ord`, a list of slots. -/
def Check.sched (k : Check) (ord : List ℕ) : List ℕ :=
  ord.filterMap fun i => k.slots.getD i none

/-- The extraction circuit of one check. -/
def Check.extract (k : Check) (xOrd zOrd : List ℕ) : List Instr :=
  if k.isX then
    [.h k.anc] ++ (k.sched xOrd).map (fun q => .cx k.anc q) ++ [.h k.anc, .meas 0 (2 ^ k.anc)]
  else
    (k.sched zOrd).map (fun q => .cx q k.anc) ++ [.meas 0 (2 ^ k.anc)]

/-- One round of syndrome extraction. -/
def round (xOrd zOrd : List ℕ) : List Instr :=
  checks.flatMap fun k => k.extract xOrd zOrd

/-- The final measurement of every data qubit in the `Z` basis. -/
def finalMeas : List Instr :=
  (List.range 9).map fun q => .meas 0 (2 ^ q)

/-- The memory experiment: `T` rounds, then the final measurements. -/
def memory (xOrd zOrd : List ℕ) (T : ℕ) : List Instr :=
  (List.replicate T (round xOrd zOrd)).flatten ++ finalMeas

/-! ### The circuit-level fault model -/

/-- The three nontrivial one-qubit Pauli faults on qubit `j` before step `k`. -/
def single (k j : ℕ) : List Mech :=
  [(k, 2 ^ j, 0, 0), (k, 0, 2 ^ j, 0), (k, 2 ^ j, 2 ^ j, 0)]

/-- The fifteen nontrivial two-qubit Pauli faults on qubits `c`, `t` before step `k`. -/
def pair (k c t : ℕ) : List Mech :=
  (List.range 15).map fun p =>
    (k, (p + 1) % 2 * 2 ^ c + (p + 1) / 4 % 2 * 2 ^ t,
      (p + 1) / 2 % 2 * 2 ^ c + (p + 1) / 8 * 2 ^ t, 0)

/-- The gate and measurement faults of a circuit whose first instruction is step `k` and whose
first measurement has index `m`. -/
def gateFaults : List Instr → ℕ → ℕ → List Mech
  | [], _, _ => []
  | .h j :: l, k, m => single (k + 1) j ++ gateFaults l (k + 1) m
  | .cx c t :: l, k, m => pair (k + 1) c t ++ gateFaults l (k + 1) m
  | .meas _ _ :: l, k, m => (k + 1, 0, 0, 2 ^ m) :: gateFaults l (k + 1) (m + 1)

/-- The circuit-level fault model of the memory experiment: one-qubit faults on every qubit at the
start of each round and before the final measurements, then the gate and measurement faults. -/
def faults (xOrd zOrd : List ℕ) (T : ℕ) : List Mech :=
  ((List.range (T + 1)).flatMap fun r =>
      (List.range numQubits).flatMap (single (r * (round xOrd zOrd).length))) ++
    gateFaults (memory xOrd zOrd T) 0 0

/-! ### Detectors and observable -/

/-- The bitmask of the measurement of check number `i` in round `r` (`0` for a negative round,
encoded by `r = 0` in `meas' r i = meas (r - 1) i`). -/
def meas' (r i : ℕ) : ℕ :=
  if r = 0 then 0 else 2 ^ (8 * (r - 1) + i)

/-- The detectors: each check compared with itself two rounds before (for an `X` check from the
second round on), and each `Z` check compared with the final data measurements. -/
def detectors (T : ℕ) : List ℕ :=
  (List.range 8).flatMap fun i =>
    let k := checks.getD i ⟨false, 0, []⟩
    ((List.range T).filterMap fun r =>
        if k.isX ∧ r = 0 then none else some (meas' (r + 1) i ^^^ meas' (r - 1) i)) ++
      if k.isX then []
      else [meas' T i ^^^ meas' (T - 1) i ^^^
        (k.slots.filterMap id).foldr (fun q acc => acc ^^^ 2 ^ (8 * T + q)) 0]

/-- The logical `Z` observable on the top row, read from the final measurements. -/
def observable (T : ℕ) : List ℕ :=
  [2 ^ (8 * T) ^^^ 2 ^ (8 * T + 1) ^^^ 2 ^ (8 * T + 2)]

/-- The hook-safe CNOT order of the `X` checks: `NW`, `NE`, `SW`, `SE`. -/
def hookSafeOrder : List ℕ := [0, 1, 2, 3]

/-- The CNOT order of the `X` checks with column hooks: `NW`, `SW`, `NE`, `SE`. -/
def hookOrder : List ℕ := [0, 2, 1, 3]

/-- The CNOT order of the `Z` checks: `NW`, `SW`, `NE`, `SE`. -/
def zOrder : List ℕ := [0, 2, 1, 3]

/-! ### Fault distances -/

set_option maxHeartbeats 0 in
-- The lower bound visits every set of at most two of the 1389 fault mechanisms.
theorem hookSafe_lower :
    checkDistLower (demH numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)
        (detectors 3))
      (demL numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)
        (observable 3)) 3 = true := by
  decide +kernel

theorem hookSafe_upper :
    checkUpperBound (demH numQubits (memory hookSafeOrder zOrder 3)
        (faults hookSafeOrder zOrder 3) (detectors 3))
      (demL numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)
        (observable 3)) 262657 3 = true := by
  decide +kernel

/-- **The hook-safe extraction circuit of the `[[9, 1, 3]]` rotated surface code has
circuit-level fault distance `3`**: no two faults of the circuit-level model cause an undetected
logical error, and three do. -/
theorem faultMinWt_hookSafe :
    faultMinWt (circuit numQubits (memory hookSafeOrder zOrder 3))
      (detectorData numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)) =
      3 := by
  exact_mod_cast faultMinWt_eq_of_certs _ _ _ _ _ hookSafe_lower hookSafe_upper

set_option maxHeartbeats 0 in
-- The lower bound visits every single fault mechanism.
theorem hook_lower :
    checkDistLower (demH numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)
        (detectors 3))
      (demL numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)
        (observable 3)) 2 = true := by
  decide +kernel

theorem hook_upper :
    checkUpperBound (demH numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)
        (detectors 3))
      (demL numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)
        (observable 3)) (2 ^ 3 + 2 ^ 326) 2 = true := by
  decide +kernel

/-- **With column hooks the extraction circuit of the `[[9, 1, 3]]` rotated surface code has
circuit-level fault distance `2`**: a data fault and one hook error cause an undetected logical
error. -/
theorem faultMinWt_hook :
    faultMinWt (circuit numQubits (memory hookOrder zOrder 3))
      (detectorData numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)) = 2 := by
  exact_mod_cast faultMinWt_eq_of_certs _ _ _ _ _ hook_lower hook_upper

end FTQCLean.Cert.RotatedSurfaceCircuit
