/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Chunks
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

Both distances are proved in the kernel from the circuit (`FTQCLean.Cert.Packed`). The column of
every fault mechanism is computed by propagating the fault and matched, in blocks of 200, with a
list of the distinct columns (`238` and `230`); `checkDistLower` runs on the distinct columns, and
the upper bound is a logical fault set of three, respectively two, mechanisms.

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

/-- The distinct columns of the Detector Error Model of the hook-safe circuit. -/
def hookSafeCols : List (ℕ × ℕ) :=
  [(256, 1), (0, 0), (4096, 1), (65792, 0), (69632, 0), (1052672, 0), (65536, 0), (1048576, 0),
      (1, 0), (768, 0), (4, 0), (12288, 0), (196608, 0), (16, 0), (3145728, 0), (64, 0), (512, 1),
      (516, 1), (8192, 1), (5, 0), (8197, 1), (8193, 1), (131584, 0), (131588, 0), (139264, 0),
      (20, 0), (139284, 0), (2105344, 0), (2105360, 0), (131072, 0), (131136, 0), (80, 0),
      (131152, 0), (2097152, 0), (2097168, 0), (3, 0), (1536, 0), (12, 0), (24576, 0), (393216, 0),
      (48, 0), (6291456, 0), (192, 0), (1024, 1), (8, 0), (1032, 1), (16384, 1), (10, 0),
      (16394, 1), (2, 0), (16386, 1), (263168, 0), (263176, 0), (278528, 0), (40, 0), (278568, 0),
      (4210688, 0), (32, 0), (4210720, 0), (262144, 0), (128, 0), (262272, 0), (160, 0),
      (262304, 0), (4194304, 0), (4194336, 0), (3072, 0), (49152, 0), (786432, 0), (12582912, 0),
      (2048, 1), (32768, 1), (526336, 0), (557056, 0), (8421376, 0), (524288, 0), (8388608, 0),
      (4097, 1), (260, 1), (4352, 0), (4356, 0), (4100, 1), (4357, 0), (4353, 0), (4101, 1),
      (261, 1), (257, 1), (69636, 0), (65796, 0), (69648, 0), (69652, 0), (1114112, 0),
      (1114128, 0), (1052688, 0), (1048592, 0), (65552, 0), (65600, 0), (65616, 0), (772, 0),
      (66048, 0), (66052, 0), (1280, 0), (12293, 0), (73728, 0), (73748, 0), (12308, 0), (17, 0),
      (73745, 0), (73733, 0), (12305, 0), (69649, 0), (69637, 0), (12289, 0), (8208, 1), (8209, 1),
      (12304, 0), (4112, 1), (4113, 1), (1056768, 0), (1056784, 0), (20480, 0), (196612, 0),
      (196672, 0), (68, 0), (131140, 0), (131076, 0), (196676, 0), (65604, 0), (65540, 0),
      (196628, 0), (139344, 0), (139332, 0), (196688, 0), (73808, 0), (73796, 0), (327680, 0),
      (3145744, 0), (5242880, 0), (8195, 1), (6, 0), (8198, 1), (8194, 1), (524, 1), (520, 1),
      (8704, 0), (8716, 0), (8204, 1), (8714, 0), (8710, 0), (8202, 1), (522, 1), (518, 1),
      (139276, 0), (131596, 0), (139272, 0), (139268, 0), (131592, 0), (8712, 0), (8708, 0),
      (24, 0), (139288, 0), (139312, 0), (139304, 0), (2228224, 0), (2228272, 0), (2105392, 0),
      (2228256, 0), (2228240, 0), (2105376, 0), (139296, 0), (139280, 0), (2097200, 0), (131120, 0),
      (96, 0), (2097248, 0), (2097232, 0), (131168, 0), (2228320, 0), (2228304, 0), (2097184, 0),
      (131264, 0), (131200, 0), (131232, 0), (1544, 0), (132096, 0), (132104, 0), (2560, 0),
      (24586, 0), (147456, 0), (147496, 0), (24616, 0), (34, 0), (147490, 0), (147466, 0),
      (24610, 0), (139298, 0), (139274, 0), (24578, 0), (16416, 1), (16418, 1), (24608, 0),
      (8224, 1), (8226, 1), (2113536, 0), (2113568, 0), (40960, 0), (393224, 0), (393344, 0),
      (136, 0), (262280, 0), (262152, 0), (393352, 0), (131208, 0), (131080, 0), (393256, 0),
      (278688, 0), (278664, 0), (393376, 0), (147616, 0), (147592, 0), (655360, 0), (6291488, 0),
      (10485760, 0), (16392, 1), (17408, 0), (17416, 0), (278536, 0), (278560, 0), (4456448, 0),
      (4456480, 0), (262176, 0), (4194432, 0), (4194464, 0), (4456576, 0), (4456608, 0),
      (264192, 0), (294912, 0), (4227072, 0)]

/-- The index in `hookSafeCols` of the column of each fault mechanism of the hook-safe circuit. -/
def hookSafeMap : List ℕ :=
  [0, 1, 0, 2, 1, 2, 2, 1, 2, 3, 1, 3, 4, 1, 4, 5, 1, 5, 6, 1, 6, 6, 1, 6, 7, 1, 7, 8, 1, 8, 9, 1,
      9, 10, 1, 10, 11, 1, 11, 12, 1, 12, 13, 1, 13, 14, 1, 14, 15, 1, 15, 16, 10, 17, 18, 19, 20,
      18, 8, 21, 22, 10, 23, 24, 25, 26, 27, 13, 28, 29, 15, 30, 29, 31, 32, 33, 13, 34, 35, 1, 35,
      36, 1, 36, 37, 1, 37, 38, 1, 38, 39, 1, 39, 40, 1, 40, 41, 1, 41, 42, 1, 42, 43, 44, 45, 46,
      47, 48, 46, 49, 50, 51, 44, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 59, 62, 63, 64, 57, 65,
      49, 1, 49, 66, 1, 66, 44, 1, 44, 67, 1, 67, 68, 1, 68, 57, 1, 57, 69, 1, 69, 60, 1, 60, 70, 1,
      70, 71, 1, 71, 71, 1, 71, 72, 1, 72, 73, 1, 73, 74, 1, 74, 75, 1, 75, 75, 1, 75, 76, 1, 76, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 8, 2, 8, 77, 2, 1,
      77, 8, 8, 77, 1, 2, 77, 8, 2, 1, 1, 8, 8, 2, 2, 77, 77, 8, 8, 1, 1, 77, 77, 2, 2, 8, 1, 8, 49,
      1, 10, 10, 0, 10, 78, 0, 1, 78, 10, 10, 78, 1, 0, 78, 10, 0, 1, 79, 10, 80, 2, 0, 81, 78, 19,
      82, 8, 83, 84, 85, 77, 86, 4, 10, 87, 3, 79, 88, 80, 10, 87, 1, 4, 88, 80, 3, 79, 1, 10, 10,
      4, 4, 87, 87, 10, 10, 1, 1, 87, 87, 4, 4, 10, 1, 10, 44, 1, 13, 13, 4, 13, 89, 4, 1, 89, 13,
      25, 90, 10, 87, 90, 25, 87, 10, 91, 13, 92, 5, 4, 93, 89, 13, 92, 1, 91, 93, 89, 5, 4, 7, 13,
      94, 6, 91, 95, 92, 13, 94, 1, 7, 95, 92, 6, 91, 1, 13, 13, 7, 7, 94, 94, 13, 13, 1, 1, 94, 94,
      7, 7, 13, 1, 13, 57, 1, 15, 15, 6, 15, 96, 6, 1, 96, 15, 15, 96, 1, 6, 96, 15, 6, 1, 1, 15,
      15, 6, 6, 96, 96, 31, 31, 13, 13, 97, 97, 95, 95, 15, 1, 15, 60, 16, 10, 17, 9, 0, 98, 78, 10,
      17, 1, 16, 98, 78, 9, 0, 99, 10, 100, 9, 3, 98, 88, 1, 99, 10, 100, 9, 3, 98, 88, 101, 18, 19,
      20, 11, 2, 102, 84, 19, 20, 1, 18, 102, 84, 11, 2, 103, 25, 104, 11, 4, 105, 90, 106, 107, 19,
      108, 109, 110, 102, 111, 18, 8, 21, 11, 2, 112, 77, 13, 113, 106, 114, 115, 116, 109, 117,
      118, 13, 119, 11, 5, 115, 93, 1, 118, 13, 119, 11, 5, 115, 93, 120, 22, 10, 23, 12, 99, 121,
      100, 10, 23, 1, 22, 121, 100, 12, 99, 29, 15, 30, 12, 6, 122, 96, 123, 124, 10, 125, 126, 127,
      121, 128, 24, 25, 26, 12, 103, 129, 104, 31, 130, 123, 131, 132, 133, 126, 134, 29, 31, 32,
      12, 6, 132, 97, 1, 29, 31, 32, 12, 6, 132, 97, 135, 27, 13, 28, 14, 118, 136, 119, 13, 28, 1,
      27, 136, 119, 14, 118, 33, 13, 34, 14, 7, 136, 94, 1, 33, 13, 34, 14, 7, 136, 94, 137, 1, 35,
      35, 18, 35, 138, 18, 1, 138, 35, 139, 140, 19, 20, 140, 139, 20, 19, 1, 35, 35, 18, 18, 138,
      138, 49, 49, 8, 8, 141, 141, 21, 21, 35, 1, 35, 8, 1, 37, 37, 16, 37, 142, 16, 1, 142, 37, 44,
      143, 10, 17, 143, 44, 17, 10, 144, 37, 145, 18, 16, 146, 142, 47, 147, 139, 148, 149, 150,
      140, 151, 24, 37, 152, 22, 144, 153, 145, 44, 154, 10, 155, 156, 157, 23, 158, 1, 37, 37, 24,
      24, 152, 152, 159, 159, 25, 25, 160, 160, 26, 26, 37, 1, 37, 10, 1, 40, 40, 24, 40, 161, 24,
      1, 161, 40, 54, 162, 159, 160, 162, 54, 160, 159, 163, 40, 164, 27, 24, 165, 161, 57, 166, 13,
      167, 168, 169, 28, 170, 33, 40, 171, 29, 163, 172, 164, 173, 174, 31, 175, 176, 177, 32, 178,
      1, 40, 40, 33, 33, 171, 171, 57, 57, 13, 13, 179, 179, 34, 34, 40, 1, 40, 13, 1, 42, 42, 29,
      42, 180, 29, 1, 180, 42, 60, 181, 15, 30, 181, 60, 30, 15, 1, 42, 42, 29, 29, 180, 180, 62,
      62, 173, 173, 182, 182, 176, 176, 42, 1, 42, 15, 43, 44, 45, 36, 16, 183, 143, 44, 45, 1, 43,
      183, 143, 36, 16, 184, 44, 185, 36, 22, 183, 156, 1, 184, 44, 185, 36, 22, 183, 156, 186, 46,
      47, 48, 38, 18, 187, 149, 47, 48, 1, 46, 187, 149, 38, 18, 188, 54, 189, 38, 24, 190, 162,
      191, 192, 47, 193, 194, 195, 187, 196, 46, 49, 50, 38, 18, 197, 141, 57, 198, 191, 199, 200,
      201, 194, 202, 203, 57, 204, 38, 27, 200, 168, 1, 203, 57, 204, 38, 27, 200, 168, 205, 51, 44,
      52, 39, 184, 206, 185, 44, 52, 1, 51, 206, 185, 39, 184, 59, 60, 61, 39, 29, 207, 181, 208,
      209, 44, 210, 211, 212, 206, 213, 53, 54, 55, 39, 188, 214, 189, 62, 215, 208, 216, 217, 218,
      211, 219, 59, 62, 63, 39, 29, 217, 182, 1, 59, 62, 63, 39, 29, 217, 182, 220, 56, 57, 58, 41,
      203, 221, 204, 57, 58, 1, 56, 221, 204, 41, 203, 64, 57, 65, 41, 33, 221, 179, 1, 64, 57, 65,
      41, 33, 221, 179, 222, 1, 49, 49, 46, 49, 50, 46, 1, 50, 49, 44, 223, 47, 48, 223, 44, 48, 47,
      1, 49, 49, 46, 46, 50, 50, 1, 1, 49, 49, 46, 46, 50, 50, 49, 1, 49, 49, 1, 44, 44, 43, 44, 45,
      43, 1, 45, 44, 1, 43, 44, 45, 43, 1, 45, 44, 224, 44, 225, 46, 43, 223, 45, 1, 224, 44, 225,
      46, 43, 223, 45, 53, 44, 226, 51, 224, 52, 225, 1, 53, 44, 226, 51, 224, 52, 225, 1, 44, 44,
      53, 53, 226, 226, 57, 57, 54, 54, 227, 227, 55, 55, 44, 1, 44, 44, 1, 57, 57, 53, 57, 227, 53,
      1, 227, 57, 1, 53, 57, 227, 53, 1, 227, 57, 228, 57, 229, 56, 53, 58, 227, 1, 228, 57, 229,
      56, 53, 58, 227, 64, 57, 65, 59, 228, 230, 229, 60, 231, 62, 232, 61, 233, 63, 234, 1, 57, 57,
      64, 64, 65, 65, 1, 1, 57, 57, 64, 64, 65, 65, 57, 1, 57, 57, 1, 60, 60, 59, 60, 61, 59, 1, 61,
      60, 1, 59, 60, 61, 59, 1, 61, 60, 1, 60, 60, 59, 59, 61, 61, 1, 1, 60, 60, 59, 59, 61, 61, 60,
      1, 60, 60, 70, 1, 70, 66, 43, 66, 43, 1, 70, 1, 70, 66, 43, 66, 43, 235, 1, 235, 66, 51, 66,
      51, 1, 235, 1, 235, 66, 51, 66, 51, 66, 71, 1, 71, 67, 46, 67, 46, 1, 71, 1, 71, 67, 46, 67,
      46, 236, 1, 236, 67, 53, 67, 53, 1, 236, 1, 236, 67, 53, 67, 53, 71, 1, 71, 67, 46, 67, 46, 1,
      71, 1, 71, 67, 46, 67, 46, 237, 1, 237, 67, 56, 67, 56, 1, 237, 1, 237, 67, 56, 67, 56, 67,
      72, 1, 72, 68, 235, 68, 235, 1, 72, 1, 72, 68, 235, 68, 235, 75, 1, 75, 68, 59, 68, 59, 1, 75,
      1, 75, 68, 59, 68, 59, 73, 1, 73, 68, 236, 68, 236, 1, 73, 1, 73, 68, 236, 68, 236, 75, 1, 75,
      68, 59, 68, 59, 1, 75, 1, 75, 68, 59, 68, 59, 68, 74, 1, 74, 69, 237, 69, 237, 1, 74, 1, 74,
      69, 237, 69, 237, 76, 1, 76, 69, 64, 69, 64, 1, 76, 1, 76, 69, 64, 69, 64, 69, 70, 71, 71, 72,
      73, 74, 75, 75, 76]

theorem hookSafe_zip_0 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 0)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_1 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 1)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_2 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 2)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_3 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 3)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_4 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 4)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_5 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 5)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_6 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 6)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_7 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 7)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_8 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 8)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_9 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 9)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_10 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 10)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_11 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 11)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_12 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 12)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip_13 :
    ((((faults hookSafeOrder zOrder 3).zip hookSafeMap).drop (100 * 13)).take 100).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true := by
  decide +kernel

theorem hookSafe_zip : ((faults hookSafeOrder zOrder 3).zip hookSafeMap).all
    (colPairOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      hookSafeCols) = true :=
  Chunks.all_of_chunks _ 100 14 _ (by decide +kernel) fun k hk => by
    interval_cases k
    exacts [hookSafe_zip_0, hookSafe_zip_1, hookSafe_zip_2, hookSafe_zip_3, hookSafe_zip_4,
      hookSafe_zip_5, hookSafe_zip_6, hookSafe_zip_7, hookSafe_zip_8, hookSafe_zip_9,
      hookSafe_zip_10, hookSafe_zip_11, hookSafe_zip_12, hookSafe_zip_13]

theorem hookSafe_map : ∀ μ < (faults hookSafeOrder zOrder 3).length,
    colMapOK numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3)
      (faults hookSafeOrder zOrder 3)
      hookSafeCols hookSafeMap μ = true :=
  colMapOK_of_zip _ _ _ _ _ _ _ (by decide +kernel) hookSafe_zip

theorem hookSafe_lower : checkDistLower (colsH hookSafeCols (detectors 3).length)
    (colsL hookSafeCols (observable 3).length) 3 = true := by
  decide +kernel

theorem hookSafe_upper :
    faultMinWt (circuit numQubits (memory hookSafeOrder zOrder 3))
      (detectorData numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)) ≤
      3 := by
  have h := faultMinWt_le_of_witness numQubits (memory hookSafeOrder zOrder 3)
    (faults hookSafeOrder zOrder 3) (detectors 3) (observable 3)
    [⟨0, by decide +kernel⟩, ⟨9, by decide +kernel⟩, ⟨18, by decide +kernel⟩] (by decide)
    ⟨0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)
  exact_mod_cast h

/-- **The hook-safe extraction circuit of the `[[9, 1, 3]]` rotated surface code has
circuit-level fault distance `3`**: no two faults of the circuit-level model cause an undetected
logical error, and three do. -/
theorem faultMinWt_hookSafe :
    faultMinWt (circuit numQubits (memory hookSafeOrder zOrder 3))
      (detectorData numQubits (memory hookSafeOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookSafeOrder zOrder 3) (faults hookSafeOrder zOrder 3)) =
      3 :=
  le_antisymm hookSafe_upper (by
    exact_mod_cast le_faultMinWt_of_merge _ _ _ _ _ _ _ hookSafe_map hookSafe_lower)

/-- The distinct columns of the Detector Error Model of the circuit with column hooks. -/
def hookCols : List (ℕ × ℕ) :=
  [(256, 1), (0, 0), (4096, 1), (65792, 0), (69632, 0), (1052672, 0), (65536, 0), (1048576, 0),
      (1, 0), (768, 0), (4, 0), (12288, 0), (196608, 0), (16, 0), (3145728, 0), (64, 0), (512, 1),
      (516, 1), (8192, 1), (5, 0), (8197, 1), (8193, 1), (131584, 0), (131588, 0), (139264, 0),
      (20, 0), (139284, 0), (2105344, 0), (2105360, 0), (131072, 0), (131136, 0), (80, 0),
      (131152, 0), (2097152, 0), (2097168, 0), (3, 0), (1536, 0), (12, 0), (24576, 0), (393216, 0),
      (48, 0), (6291456, 0), (192, 0), (1024, 1), (8, 0), (1032, 1), (16384, 1), (10, 0),
      (16394, 1), (2, 0), (16386, 1), (263168, 0), (263176, 0), (278528, 0), (40, 0), (278568, 0),
      (4210688, 0), (32, 0), (4210720, 0), (262144, 0), (128, 0), (262272, 0), (160, 0),
      (262304, 0), (4194304, 0), (4194336, 0), (3072, 0), (49152, 0), (786432, 0), (12582912, 0),
      (2048, 1), (32768, 1), (526336, 0), (557056, 0), (8421376, 0), (524288, 0), (8388608, 0),
      (4097, 1), (260, 1), (65536, 1), (65540, 1), (65796, 0), (69636, 0), (4100, 1), (69637, 0),
      (69633, 0), (4101, 1), (65541, 1), (65537, 1), (69648, 0), (69652, 0), (4096, 0), (4112, 0),
      (65552, 0), (1048592, 0), (1052688, 0), (65600, 0), (65616, 0), (772, 0), (66048, 0),
      (66052, 0), (1280, 0), (12293, 0), (73728, 0), (73748, 0), (12308, 0), (17, 0), (73745, 0),
      (73733, 0), (12305, 0), (69649, 0), (12289, 0), (8208, 1), (8209, 1), (12304, 0), (4112, 1),
      (4113, 1), (1056768, 0), (1056784, 0), (20480, 0), (196612, 0), (196672, 0), (68, 0),
      (131140, 0), (131076, 0), (196676, 0), (65604, 0), (65540, 0), (196628, 0), (139344, 0),
      (139332, 0), (196688, 0), (73808, 0), (73796, 0), (327680, 0), (3145744, 0), (5242880, 0),
      (8195, 1), (6, 0), (8198, 1), (8194, 1), (524, 1), (520, 1), (131072, 1), (131084, 1),
      (131596, 0), (131080, 1), (131076, 1), (131592, 0), (139276, 0), (8204, 1), (139274, 0),
      (139270, 0), (8202, 1), (131082, 1), (131078, 1), (24, 0), (139288, 0), (139312, 0),
      (139304, 0), (8192, 0), (8240, 0), (131120, 0), (96, 0), (8288, 0), (8272, 0), (131168, 0),
      (139360, 0), (2097200, 0), (2105392, 0), (2097184, 0), (2105376, 0), (8224, 0), (8208, 0),
      (131264, 0), (131200, 0), (131232, 0), (1544, 0), (132096, 0), (132104, 0), (2560, 0),
      (24586, 0), (147456, 0), (147496, 0), (24616, 0), (34, 0), (147490, 0), (147466, 0),
      (24610, 0), (139298, 0), (24578, 0), (16416, 1), (16418, 1), (24608, 0), (8224, 1), (8226, 1),
      (2113536, 0), (2113568, 0), (40960, 0), (393224, 0), (393344, 0), (136, 0), (262280, 0),
      (262152, 0), (393352, 0), (131208, 0), (131080, 0), (393256, 0), (278688, 0), (278664, 0),
      (393376, 0), (147616, 0), (147592, 0), (655360, 0), (6291488, 0), (10485760, 0), (16392, 1),
      (262144, 1), (262152, 1), (278536, 0), (278560, 0), (16384, 0), (16416, 0), (262176, 0),
      (16512, 0), (16544, 0), (278656, 0), (264192, 0), (294912, 0), (4227072, 0)]

/-- The index in `hookCols` of the column of each fault mechanism of the circuit with column
hooks. -/
def hookMap : List ℕ :=
  [0, 1, 0, 2, 1, 2, 2, 1, 2, 3, 1, 3, 4, 1, 4, 5, 1, 5, 6, 1, 6, 6, 1, 6, 7, 1, 7, 8, 1, 8, 9, 1,
      9, 10, 1, 10, 11, 1, 11, 12, 1, 12, 13, 1, 13, 14, 1, 14, 15, 1, 15, 16, 10, 17, 18, 19, 20,
      18, 8, 21, 22, 10, 23, 24, 25, 26, 27, 13, 28, 29, 15, 30, 29, 31, 32, 33, 13, 34, 35, 1, 35,
      36, 1, 36, 37, 1, 37, 38, 1, 38, 39, 1, 39, 40, 1, 40, 41, 1, 41, 42, 1, 42, 43, 44, 45, 46,
      47, 48, 46, 49, 50, 51, 44, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 59, 62, 63, 64, 57, 65,
      49, 1, 49, 66, 1, 66, 44, 1, 44, 67, 1, 67, 68, 1, 68, 57, 1, 57, 69, 1, 69, 60, 1, 60, 70, 1,
      70, 71, 1, 71, 71, 1, 71, 72, 1, 72, 73, 1, 73, 74, 1, 74, 75, 1, 75, 75, 1, 75, 76, 1, 76, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 8, 2, 8, 77, 2, 1,
      77, 8, 8, 77, 1, 2, 77, 8, 2, 1, 1, 8, 8, 2, 2, 77, 77, 8, 8, 1, 1, 77, 77, 2, 2, 8, 1, 8, 49,
      1, 10, 10, 0, 10, 78, 0, 1, 78, 10, 10, 78, 1, 0, 78, 10, 0, 1, 79, 10, 80, 3, 0, 81, 78, 10,
      80, 1, 79, 81, 78, 3, 0, 4, 10, 82, 2, 79, 83, 80, 19, 84, 8, 85, 86, 87, 77, 88, 1, 10, 10,
      4, 4, 82, 82, 10, 10, 1, 1, 82, 82, 4, 4, 10, 1, 10, 44, 1, 13, 13, 4, 13, 89, 4, 1, 89, 13,
      25, 90, 10, 82, 90, 25, 82, 10, 91, 13, 92, 6, 4, 93, 89, 13, 92, 1, 91, 93, 89, 6, 4, 7, 13,
      94, 5, 91, 95, 92, 13, 94, 1, 7, 95, 92, 5, 91, 1, 13, 13, 7, 7, 94, 94, 13, 13, 1, 1, 94, 94,
      7, 7, 13, 1, 13, 57, 1, 15, 15, 6, 15, 96, 6, 1, 96, 15, 15, 96, 1, 6, 96, 15, 6, 1, 1, 15,
      15, 6, 6, 96, 96, 31, 31, 13, 13, 97, 97, 93, 93, 15, 1, 15, 60, 16, 10, 17, 9, 0, 98, 78, 10,
      17, 1, 16, 98, 78, 9, 0, 99, 10, 100, 9, 3, 98, 81, 1, 99, 10, 100, 9, 3, 98, 81, 101, 18, 19,
      20, 11, 2, 102, 86, 19, 20, 1, 18, 102, 86, 11, 2, 103, 25, 104, 11, 4, 105, 90, 106, 107, 19,
      108, 109, 110, 102, 84, 18, 8, 21, 11, 2, 111, 77, 13, 112, 106, 113, 114, 115, 109, 116, 117,
      13, 118, 11, 5, 114, 95, 1, 117, 13, 118, 11, 5, 114, 95, 119, 22, 10, 23, 12, 99, 120, 100,
      10, 23, 1, 22, 120, 100, 12, 99, 29, 15, 30, 12, 6, 121, 96, 122, 123, 10, 124, 125, 126, 120,
      127, 24, 25, 26, 12, 103, 128, 104, 31, 129, 122, 130, 131, 132, 125, 133, 29, 31, 32, 12, 6,
      131, 97, 1, 29, 31, 32, 12, 6, 131, 97, 134, 27, 13, 28, 14, 117, 135, 118, 13, 28, 1, 27,
      135, 118, 14, 117, 33, 13, 34, 14, 7, 135, 94, 1, 33, 13, 34, 14, 7, 135, 94, 136, 1, 35, 35,
      18, 35, 137, 18, 1, 137, 35, 138, 139, 19, 20, 139, 138, 20, 19, 1, 35, 35, 18, 18, 137, 137,
      49, 49, 8, 8, 140, 140, 21, 21, 35, 1, 35, 8, 1, 37, 37, 16, 37, 141, 16, 1, 141, 37, 44, 142,
      10, 17, 142, 44, 17, 10, 143, 37, 144, 22, 16, 145, 141, 44, 146, 10, 147, 148, 142, 23, 17,
      24, 37, 149, 18, 143, 150, 144, 47, 151, 138, 152, 153, 154, 139, 155, 1, 37, 37, 24, 24, 149,
      149, 156, 156, 25, 25, 157, 157, 26, 26, 37, 1, 37, 10, 1, 40, 40, 24, 40, 158, 24, 1, 158,
      40, 54, 159, 156, 157, 159, 54, 157, 156, 160, 40, 161, 29, 24, 162, 158, 163, 164, 31, 165,
      166, 167, 32, 129, 33, 40, 168, 27, 160, 169, 161, 57, 170, 13, 34, 171, 172, 28, 173, 1, 40,
      40, 33, 33, 168, 168, 57, 57, 13, 13, 170, 170, 34, 34, 40, 1, 40, 13, 1, 42, 42, 29, 42, 174,
      29, 1, 174, 42, 60, 175, 15, 30, 175, 60, 30, 15, 1, 42, 42, 29, 29, 174, 174, 62, 62, 163,
      163, 176, 176, 166, 166, 42, 1, 42, 15, 43, 44, 45, 36, 16, 177, 142, 44, 45, 1, 43, 177, 142,
      36, 16, 178, 44, 179, 36, 22, 177, 148, 1, 178, 44, 179, 36, 22, 177, 148, 180, 46, 47, 48,
      38, 18, 181, 153, 47, 48, 1, 46, 181, 153, 38, 18, 182, 54, 183, 38, 24, 184, 159, 185, 186,
      47, 187, 188, 189, 181, 151, 46, 49, 50, 38, 18, 190, 140, 57, 191, 185, 192, 193, 194, 188,
      195, 196, 57, 197, 38, 27, 193, 171, 1, 196, 57, 197, 38, 27, 193, 171, 198, 51, 44, 52, 39,
      178, 199, 179, 44, 52, 1, 51, 199, 179, 39, 178, 59, 60, 61, 39, 29, 200, 175, 201, 202, 44,
      203, 204, 205, 199, 206, 53, 54, 55, 39, 182, 207, 183, 62, 208, 201, 209, 210, 211, 204, 212,
      59, 62, 63, 39, 29, 210, 176, 1, 59, 62, 63, 39, 29, 210, 176, 213, 56, 57, 58, 41, 196, 214,
      197, 57, 58, 1, 56, 214, 197, 41, 196, 64, 57, 65, 41, 33, 214, 170, 1, 64, 57, 65, 41, 33,
      214, 170, 215, 1, 49, 49, 46, 49, 50, 46, 1, 50, 49, 44, 216, 47, 48, 216, 44, 48, 47, 1, 49,
      49, 46, 46, 50, 50, 1, 1, 49, 49, 46, 46, 50, 50, 49, 1, 49, 49, 1, 44, 44, 43, 44, 45, 43, 1,
      45, 44, 1, 43, 44, 45, 43, 1, 45, 44, 217, 44, 218, 51, 43, 52, 45, 1, 217, 44, 218, 51, 43,
      52, 45, 53, 44, 219, 46, 217, 216, 218, 1, 53, 44, 219, 46, 217, 216, 218, 1, 44, 44, 53, 53,
      219, 219, 57, 57, 54, 54, 220, 220, 55, 55, 44, 1, 44, 44, 1, 57, 57, 53, 57, 220, 53, 1, 220,
      57, 1, 53, 57, 220, 53, 1, 220, 57, 221, 57, 222, 59, 53, 223, 220, 60, 224, 62, 225, 61, 226,
      63, 208, 64, 57, 65, 56, 221, 58, 222, 1, 64, 57, 65, 56, 221, 58, 222, 1, 57, 57, 64, 64, 65,
      65, 1, 1, 57, 57, 64, 64, 65, 65, 57, 1, 57, 57, 1, 60, 60, 59, 60, 61, 59, 1, 61, 60, 1, 59,
      60, 61, 59, 1, 61, 60, 1, 60, 60, 59, 59, 61, 61, 1, 1, 60, 60, 59, 59, 61, 61, 60, 1, 60, 60,
      70, 1, 70, 66, 43, 66, 43, 1, 70, 1, 70, 66, 43, 66, 43, 227, 1, 227, 66, 51, 66, 51, 1, 227,
      1, 227, 66, 51, 66, 51, 66, 71, 1, 71, 67, 46, 67, 46, 1, 71, 1, 71, 67, 46, 67, 46, 228, 1,
      228, 67, 53, 67, 53, 1, 228, 1, 228, 67, 53, 67, 53, 71, 1, 71, 67, 46, 67, 46, 1, 71, 1, 71,
      67, 46, 67, 46, 229, 1, 229, 67, 56, 67, 56, 1, 229, 1, 229, 67, 56, 67, 56, 67, 72, 1, 72,
      68, 227, 68, 227, 1, 72, 1, 72, 68, 227, 68, 227, 75, 1, 75, 68, 59, 68, 59, 1, 75, 1, 75, 68,
      59, 68, 59, 73, 1, 73, 68, 228, 68, 228, 1, 73, 1, 73, 68, 228, 68, 228, 75, 1, 75, 68, 59,
      68, 59, 1, 75, 1, 75, 68, 59, 68, 59, 68, 74, 1, 74, 69, 229, 69, 229, 1, 74, 1, 74, 69, 229,
      69, 229, 76, 1, 76, 69, 64, 69, 64, 1, 76, 1, 76, 69, 64, 69, 64, 69, 70, 71, 71, 72, 73, 74,
      75, 75, 76]

theorem hook_zip_0 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 0)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_1 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 1)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_2 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 2)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_3 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 3)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_4 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 4)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_5 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 5)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_6 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 6)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_7 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 7)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_8 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 8)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_9 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 9)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_10 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 10)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_11 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 11)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_12 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 12)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip_13 :
    ((((faults hookOrder zOrder 3).zip hookMap).drop (100 * 13)).take 100).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true := by
  decide +kernel

theorem hook_zip : ((faults hookOrder zOrder 3).zip hookMap).all
    (colPairOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      hookCols) = true :=
  Chunks.all_of_chunks _ 100 14 _ (by decide +kernel) fun k hk => by
    interval_cases k
    exacts [hook_zip_0, hook_zip_1, hook_zip_2, hook_zip_3, hook_zip_4, hook_zip_5, hook_zip_6,
      hook_zip_7, hook_zip_8, hook_zip_9, hook_zip_10, hook_zip_11, hook_zip_12, hook_zip_13]

theorem hook_map : ∀ μ < (faults hookOrder zOrder 3).length,
    colMapOK numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3)
      (faults hookOrder zOrder 3)
      hookCols hookMap μ = true :=
  colMapOK_of_zip _ _ _ _ _ _ _ (by decide +kernel) hook_zip

theorem hook_lower : checkDistLower (colsH hookCols (detectors 3).length)
    (colsL hookCols (observable 3).length) 2 = true := by
  decide +kernel

theorem hook_upper :
    faultMinWt (circuit numQubits (memory hookOrder zOrder 3))
      (detectorData numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)) ≤ 2 := by
  have h := faultMinWt_le_of_witness numQubits (memory hookOrder zOrder 3)
    (faults hookOrder zOrder 3) (detectors 3) (observable 3)
    [⟨3, by decide +kernel⟩, ⟨326, by decide +kernel⟩] (by decide) ⟨0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)
  exact_mod_cast h

/-- **With column hooks the extraction circuit of the `[[9, 1, 3]]` rotated surface code has
circuit-level fault distance `2`**: a data fault and one hook error cause an undetected logical
error. -/
theorem faultMinWt_hook :
    faultMinWt (circuit numQubits (memory hookOrder zOrder 3))
      (detectorData numQubits (memory hookOrder zOrder 3) (detectors 3) (observable 3))
      (faultModel numQubits (memory hookOrder zOrder 3) (faults hookOrder zOrder 3)) = 2 :=
  le_antisymm hook_upper (by
    exact_mod_cast le_faultMinWt_of_merge _ _ _ _ _ _ _ hook_map hook_lower)

end FTQCLean.Cert.RotatedSurfaceCircuit
