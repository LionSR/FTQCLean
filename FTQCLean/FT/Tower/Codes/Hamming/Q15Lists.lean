/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Num
import FTQCLean.FT.Tower.Register.RNumData

/-!
# The lists read by the checks of the register gadgets of `Q_4`

The data of the finite checks of the fault-free register fragments of the `[[15, 7, 3]]` quantum
Hamming code `Q_4` (Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its
`K_{r_l}` logical qubits; Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Sections 5.2, 12.3 and 12.4): the checks of the code, its logical operators, and the parities
read by the rules of the preparations and of error correction, as lists of positions.

## Main definitions

* `FTQCLean.Tower.Hamming.Q15.chk`, `FTQCLean.Tower.Hamming.Q15.lgl`: the checks and the logical
  operators.
* `FTQCLean.Tower.Hamming.Q15.dZero`, `FTQCLean.Tower.Hamming.Q15.dEC`: the parities.
-/

namespace FTQCLean.Tower.Hamming.Q15

/-! ### The lists -/

/-- Seven logical qubits per block of `Q_4`. -/
theorem hK : 0 < 7 := by decide

/-- The checks of `Q_4`: the supports of the four rows of the Hamming matrix (Gottesman,
Section 5.2). -/
def chk : List (List (Fin 15)) :=
  [[0, 2, 4, 6, 8, 10, 12, 14], [1, 2, 5, 6, 9, 10, 13, 14], [3, 4, 5, 6, 11, 12, 13, 14],
    [7, 8, 9, 10, 11, 12, 13, 14]]

/-- The supports of the seven logical masks of `Q_4` (`Q15.lvec`). -/
def lgl : Fin 7 → List (Fin 15) :=
  ![[2, 3, 5, 7, 8], [0, 4, 5, 7, 9], [1, 3, 4, 8, 9], [1, 2, 4, 7, 11], [0, 1, 5, 8, 11],
    [0, 2, 3, 9, 11], [6, 7, 8, 9, 11]]

/-- The supports of the rows of the class matrix `Q15.clsMat`: the checks, then the logical
masks. -/
def clsL (i : Fin 11) : List (Fin 15) :=
  if h : i.val < 4 then chk.getD i.val [] else lgl ⟨i.val - 4, by omega⟩

/-- The positions of the outcomes read by the list of positions `l` of a block measured from the
position `s`. -/
def rowP (s : ℕ) (l : List (Fin 15)) : List ℕ := l.map fun b => s + b.val

/-- **The parities read by the rules of the preparations**: the classes of the two check blocks
of `Q15.ruleZero` and `Q15.rulePlus`. -/
def dZero : List (List ℕ) := [144, 174].flatMap fun s => (List.finRange 11).map fun i =>
  rowP s (clsL i)

/-- **The parities read by the rule of error correction** `Q15.ruleEC`: the syndromes of the two
syndrome blocks and the classes of the four verification blocks. -/
def dEC : List (List ℕ) :=
  ([204, 423].flatMap fun s => (List.finRange 4).map fun i => rowP s (clsL (Fin.castLE
    (by norm_num) i))) ++
    [101, 174, 320, 393].flatMap fun s => (List.finRange 11).map fun i => rowP s (clsL i)

end FTQCLean.Tower.Hamming.Q15
