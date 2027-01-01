/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PulseCircuit

/-!
# The published circuits of repeated error correction with neutral atoms

The experiment of `2506.20661` measures the checks of a surface code of distance `5` in four rounds
and then all data atoms. This file writes down its circuit: the gate layers are those of the circuit
file that is published with the paper. For distance `3` the paper removes atoms and does not modify
the circuit. The remaining atoms form one of the four quadrants of the array.

The atoms have the numbers `0, …, 48` of the circuit file: the data atom in row `i` and column `j`
has the number `10 i + j + 2`, for `i, j < 5`, and the other `24` numbers are ancillas. In every
round the ancillas move to four neighbouring positions, and a global pulse applies a controlled-`Z`
gate to every pair of neighbours. The four layers are the same in all rounds, but their order
changes. A move of the atoms is a step in which all atoms are idle. Every round uses a new block of
ancilla atoms. The atoms on two opposite sides of the array have pulses at different times, since
they take part in two layers only.

The circuit file prepares and measures the logical qubit in the `X` basis. For the `Z` basis the
first and the last pulse act on the other sublattice of the data atoms (Extended Data Fig. 6c).

Source: `2506.20661`, Methods, Extended Data Fig. 6, and the file
`Stim_circuit_repeated_QEC_Xbasis` of its ancillary files. This file covers distance `5` in the `X`
basis only. The other circuits follow the description in the paper. Their logical observables are a
row or a column in the middle of the array, which is a choice made here.

## Main definitions

* `NeutralAtom.Step`: a step of the circuit: a layer of pulses or gates, a move, a measurement.
* `NeutralAtom.layerA`, …, `NeutralAtom.layerD`: the four layers of controlled-`Z` gates.
* `NeutralAtom.qecRound`, `NeutralAtom.schedule`: a round and the whole circuit.
* `NeutralAtom.AtomSet`: the full array or a quadrant.
* `NeutralAtom.AtomSet.ops`: the circuit on the numbered qubits, with new ancillas in every round.
* `NeutralAtom.AtomSet.detectors`, `NeutralAtom.AtomSet.observable`: the detectors and the logical
  observable.

## Main results

* `NeutralAtom.detectors_full`: the detectors are those of the circuit file.
* `NeutralAtom.length_schedule`: the numbers of steps.
* `NeutralAtom.measured_qubits`: the measurement `m` is that of the qubit `m`.
-/

namespace NeutralAtom

/-! ### The atoms -/

/-- The data atoms, in the order of their measurement. -/
def dataAtoms : List ℕ :=
  [2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 32, 33, 34, 35, 36, 42, 43, 44, 45, 46]

/-- The ancilla atoms, in the order of their measurement. -/
def ancillaAtoms : List ℕ :=
  [0, 1, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21, 27, 28, 29, 30, 31, 37, 38, 39, 40, 41, 47, 48]

/-- The data atoms with even `i + j`. -/
def evenData : List ℕ := [2, 4, 6, 13, 15, 22, 24, 26, 33, 35, 42, 44, 46]

/-- The data atoms with odd `i + j`. -/
def oddData : List ℕ := [3, 5, 12, 14, 16, 23, 25, 32, 34, 36, 43, 45]

/-- The ancillas whose checks are products of `X` on data atoms of `evenData` and `Z` on data atoms
of `oddData`. -/
def evenAncillas : List ℕ := [7, 9, 11, 17, 19, 21, 27, 29, 31, 37, 39, 41]

/-- The ancillas whose checks are products of `Z` on data atoms of `evenData` and `X` on data atoms
of `oddData`. -/
def oddAncillas : List ℕ := [0, 1, 8, 10, 18, 20, 28, 30, 38, 40, 47, 48]

/-! ### The layers of gates -/

/-- The first layer of controlled-`Z` gates: the data atom to the lower left of every ancilla. -/
def layerA : List (ℕ × ℕ) :=
  [(2, 0), (4, 1), (13, 8), (15, 10), (22, 18), (24, 20), (33, 28), (35, 30), (42, 38), (44, 40),
    (7, 12), (9, 14), (11, 16), (19, 23), (21, 25), (27, 32), (29, 34), (31, 36), (39, 43),
    (41, 45)]

/-- The second layer of controlled-`Z` gates: the data atom to the upper left of every ancilla. -/
def layerB : List (ℕ × ℕ) :=
  [(3, 8), (5, 10), (12, 18), (14, 20), (23, 28), (25, 30), (32, 38), (34, 40), (43, 47), (45, 48),
    (7, 2), (9, 4), (11, 6), (19, 13), (21, 15), (27, 22), (29, 24), (31, 26), (39, 33), (41, 35)]

/-- The third layer of controlled-`Z` gates: the data atom to the lower right of every ancilla. -/
def layerC : List (ℕ × ℕ) :=
  [(3, 0), (5, 1), (14, 8), (16, 10), (23, 18), (25, 20), (34, 28), (36, 30), (43, 38), (45, 40),
    (7, 13), (9, 15), (17, 22), (19, 24), (21, 26), (27, 33), (29, 35), (37, 42), (39, 44),
    (41, 46)]

/-- The fourth layer of controlled-`Z` gates: the data atom to the upper right of every ancilla. -/
def layerD : List (ℕ × ℕ) :=
  [(4, 8), (6, 10), (13, 18), (15, 20), (24, 28), (26, 30), (33, 38), (35, 40), (44, 47), (46, 48),
    (7, 3), (9, 5), (17, 12), (19, 14), (21, 16), (27, 23), (29, 25), (37, 32), (39, 34), (41, 36)]

/-- A step of the circuit. In the steps `move` and `exchange` all atoms are idle. -/
inductive Step
  /-- The rotation `Y(π / 2)` of the atoms `l`. -/
  | sqrtY (l : List ℕ) : Step
  /-- The rotation `Y(- π / 2)` of the atoms `l`. -/
  | sqrtYDag (l : List ℕ) : Step
  /-- The rotation `Y(π)` of the atoms `l`. -/
  | y (l : List ℕ) : Step
  /-- A global pulse: controlled-`Z` gates on the pairs `l`. -/
  | cz (l : List (ℕ × ℕ)) : Step
  /-- The ancillas move to or from their positions for a gate. -/
  | move : Step
  /-- A block of ancillas moves between the entangling zone and the storage zone. -/
  | exchange : Step
  /-- The measurement of the atoms `l` in the `Z` basis. -/
  | meas (l : List ℕ) : Step
  deriving DecidableEq

/-- A round of the measurement of the checks, with the layers `c₁, c₂, c₃, c₄` of gates. The
ancillas `early` take part in the first two layers only, and the ancillas `late` in the last two. -/
def qecRound (early late : List ℕ) (c₁ c₂ c₃ c₄ : List (ℕ × ℕ)) : List Step :=
  [.exchange,
    .sqrtY (ancillaAtoms.filter fun a => !late.contains a), .move, .cz c₁, .move,
    .sqrtY dataAtoms, .y early, .move, .cz c₂, .move,
    .sqrtY early, .y (dataAtoms ++ ancillaAtoms), .sqrtY late, .move, .cz c₃, .move,
    .sqrtY dataAtoms, .y late, .move, .cz c₄, .move,
    .sqrtY (ancillaAtoms.filter fun a => !early.contains a), .exchange,
    .y (dataAtoms ++ ancillaAtoms), .meas ancillaAtoms]

/-- The four rounds of the circuit. -/
def rounds : List (List Step) :=
  [qecRound [11, 31] [17, 37] layerA layerB layerC layerD,
    qecRound [0, 1] [47, 48] layerA layerC layerB layerD,
    qecRound [47, 48] [0, 1] layerD layerB layerC layerA,
    qecRound [17, 37] [11, 31] layerD layerC layerB layerA]

/-- The basis in which the logical qubit is prepared and measured. -/
inductive LogicalBasis
  /-- The basis of the published circuit file. -/
  | X
  /-- The other basis. -/
  | Z
  deriving DecidableEq

/-- The data atoms with a pulse before the first round and after the last round. -/
def LogicalBasis.rotated : LogicalBasis → List ℕ
  | .X => evenData
  | .Z => oddData

/-- The ancillas whose first outcome is deterministic. -/
def LogicalBasis.firstAncillas : LogicalBasis → List ℕ
  | .X => evenAncillas
  | .Z => oddAncillas

/-- **The published circuit**, step by step. All atoms start in `|0⟩`. -/
def schedule (b : LogicalBasis) : List Step :=
  .sqrtYDag b.rotated :: rounds.flatten ++ [.sqrtYDag b.rotated, .meas dataAtoms]

/-- The circuit has `103` steps: `16` layers of controlled-`Z` gates, `40` steps in which atoms
move, `42` layers of pulses and `5` measurements. -/
theorem length_schedule (b : LogicalBasis) :
    (schedule b).length = 103 ∧
      ((schedule b).filter fun s => s matches .cz _).length = 16 ∧
      ((schedule b).filter fun s => s matches .move | .exchange).length = 40 ∧
      ((schedule b).filter fun s => s matches .meas _).length = 5 := by
  cases b <;> decide +kernel

/-! ### The full array and its quadrants -/

/-- The atoms of an experiment: the full array for distance `5`, or one of the four quadrants for
distance `3`. -/
inductive AtomSet
  /-- All atoms. -/
  | full
  /-- The quadrant with the upper (`lower = false`) or lower rows and the left (`right = false`) or
  right columns. -/
  | quadrant (lower right : Bool)
  deriving DecidableEq

namespace AtomSet

/-- The data atoms of the experiment. -/
def data : AtomSet → List ℕ
  | full => dataAtoms
  | quadrant false false => [2, 3, 4, 12, 13, 14, 22, 23, 24]
  | quadrant false true => [4, 5, 6, 14, 15, 16, 24, 25, 26]
  | quadrant true false => [22, 23, 24, 32, 33, 34, 42, 43, 44]
  | quadrant true true => [24, 25, 26, 34, 35, 36, 44, 45, 46]

/-- The ancilla atoms of the experiment. -/
def ancillas : AtomSet → List ℕ
  | full => ancillaAtoms
  | quadrant false false => [0, 7, 8, 9, 17, 18, 19, 28]
  | quadrant false true => [1, 9, 10, 11, 19, 20, 21, 30]
  | quadrant true false => [18, 27, 28, 29, 37, 38, 39, 47]
  | quadrant true true => [20, 29, 30, 31, 39, 40, 41, 48]

/-- The data atoms of the logical observable: the middle row for the basis `X` and the middle column
for the basis `Z`. -/
def observableAtoms : AtomSet → LogicalBasis → List ℕ
  | full, .X => [22, 23, 24, 25, 26]
  | full, .Z => [4, 14, 24, 34, 44]
  | quadrant false false, .X => [12, 13, 14]
  | quadrant false false, .Z => [3, 13, 23]
  | quadrant false true, .X => [14, 15, 16]
  | quadrant false true, .Z => [5, 15, 25]
  | quadrant true false, .X => [32, 33, 34]
  | quadrant true false, .Z => [23, 33, 43]
  | quadrant true true, .X => [34, 35, 36]
  | quadrant true true, .Z => [25, 35, 45]

/-- The number of qubits: a new block of ancillas in each of the four rounds, and the data atoms. -/
def numQubits (A : AtomSet) : ℕ := 4 * A.ancillas.length + A.data.length

instance (A : AtomSet) : NeZero A.numQubits := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> exact ⟨by decide⟩

theorem numQubits_full : full.numQubits = 121 := rfl

theorem numQubits_quadrant (l r : Bool) : (quadrant l r).numQubits = 41 := by
  cases l <;> cases r <;> rfl

/-- The number of the qubit for the atom `a` in the round `r`. It is also the number of the
measurement of this qubit. -/
def qubit (A : AtomSet) (r a : ℕ) : ℕ :=
  if A.ancillas.contains a then r * A.ancillas.length + A.ancillas.idxOf a
    else 4 * A.ancillas.length + A.data.idxOf a

/-- Whether the atom `a` is present. -/
def has (A : AtomSet) (a : ℕ) : Bool := A.data.contains a || A.ancillas.contains a

/-- The operations of a step in the round `r` on the atoms that are present. A gate without one of
its two atoms does nothing. -/
def stepOps (A : AtomSet) (r : ℕ) : Step → List PulseOp
  | .sqrtY l => (l.filter A.has).map fun a => .sqrtY (A.qubit r a)
  | .sqrtYDag l => (l.filter A.has).map fun a => .sqrtYDag (A.qubit r a)
  | .y l => (l.filter A.has).map fun a => .y (A.qubit r a)
  | .cz l => (l.filter fun p => A.has p.1 && A.has p.2).map fun p =>
      .cz (A.qubit r p.1) (A.qubit r p.2)
  | .meas l => (l.filter A.has).map fun a => .meas (A.qubit r a)
  | .move => []
  | .exchange => []

/-- The operations of the round `r`. -/
def roundOps (A : AtomSet) (r : ℕ) : List PulseOp :=
  (rounds.getD r []).flatMap (A.stepOps r)

/-- The operations after the last round. -/
def readoutOps (A : AtomSet) (b : LogicalBasis) : List PulseOp :=
  A.stepOps 0 (.sqrtYDag b.rotated) ++ A.stepOps 0 (.meas dataAtoms)

/-- The operations from the start of the round `r` to the end. -/
def opsFrom (A : AtomSet) (b : LogicalBasis) (r : ℕ) : List PulseOp :=
  ((List.range 4).drop r).flatMap A.roundOps ++ A.readoutOps b

/-- **The operations of the experiment** on the atoms `A`, for a start in `|0 … 0⟩`. -/
def ops (A : AtomSet) (b : LogicalBasis) : List PulseOp :=
  A.stepOps 0 (.sqrtYDag b.rotated) ++ A.opsFrom b 0

/-! ### Detectors -/

/-- The data atoms of the check of the ancilla `a`, in the order of the layers. -/
def support (A : AtomSet) (a : ℕ) : List ℕ :=
  (layerB ++ layerD ++ layerA ++ layerC).filterMap fun p =>
    if p.1 = a ∧ A.has p.2 then some p.2 else if p.2 = a ∧ A.has p.1 then some p.1 else none

/-- **The detectors**, as lists of measurements: the first outcomes of one type of checks, the
parities of the outcomes of the same check in consecutive rounds, and the parities of the last
outcome of a check of this type and of the outcomes of its data atoms. -/
def detectors (A : AtomSet) (b : LogicalBasis) : List (List ℕ) :=
  ((A.ancillas.filter b.firstAncillas.contains).map fun a => [A.qubit 0 a]) ++
    ([1, 2, 3].flatMap fun r => A.ancillas.map fun a => [A.qubit r a, A.qubit (r - 1) a]) ++
    ((A.ancillas.filter b.firstAncillas.contains).map fun a =>
      A.qubit 3 a :: (A.support a).map (A.qubit 0))

/-- The measurements of the logical observable. -/
def observable (A : AtomSet) (b : LogicalBasis) : List ℕ :=
  (A.observableAtoms b).map (A.qubit 0)

end AtomSet

/-- The detectors of the circuit file after a measurement. The entry `k` stands for the measurement
that is `k` places before the end of the record. -/
def fileDetectors : List (List (List ℕ)) :=
  [[[22], [20], [18], [17], [15], [13], [12], [10], [8], [7], [5], [3]],
    (List.range 24).map fun i => [24 - i, 48 - i],
    (List.range 24).map fun i => [24 - i, 48 - i],
    (List.range 24).map fun i => [24 - i, 48 - i],
    [[47, 20, 19, 25, 24], [45, 18, 17, 23, 22], [43, 16, 21], [42, 15, 20], [40, 14, 13, 19, 18],
      [38, 12, 11, 17, 16], [37, 10, 9, 15, 14], [35, 8, 7, 13, 12], [33, 6, 11], [32, 5, 10],
      [30, 4, 3, 9, 8], [28, 2, 1, 7, 6]]]

/-- The numbers of measurements of the circuit file after each measurement step. -/
def recordLengths : List ℕ := [24, 48, 72, 96, 121]

/-- **The detectors and the logical observable for distance `5` in the basis `X` are those of the
circuit file.** The measurements of a detector may be listed in a different order. -/
theorem detectors_full :
    List.Forall₂ List.Perm (AtomSet.full.detectors .X)
        ((recordLengths.zip fileDetectors).flatMap fun p => p.2.map fun d => d.map (p.1 - ·)) ∧
      AtomSet.full.observable .X = [15, 14, 13, 12, 11].map (121 - ·) := by
  decide +kernel

/-- There are `96` detectors for distance `5` and `32` detectors for distance `3`. -/
theorem length_detectors (b : LogicalBasis) :
    (AtomSet.full.detectors b).length = 96 ∧
      ∀ l r, ((AtomSet.quadrant l r).detectors b).length = 32 := by
  cases b <;> decide +kernel

/-- The measurement with the number `m` is that of the qubit `m`. -/
theorem measured_qubits (A : AtomSet) (b : LogicalBasis) :
    ((A.ops b).filterMap fun g => match g with
      | .meas q => some q
      | _ => none) = List.range A.numQubits := by
  rcases A with _ | ⟨_ | _, _ | _⟩ <;> cases b <;> decide +kernel

end NeutralAtom
