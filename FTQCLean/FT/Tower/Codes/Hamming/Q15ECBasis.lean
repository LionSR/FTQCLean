/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15ECSweep

/-!
# The basis errors of the input of error correction of `Q_4`

The fault-free runs of Steane's error correction of the `[[15, 7, 3]]` quantum Hamming code `Q_4`
(Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.4) from the `30`
basis errors `X_j`, `Z_j` of the input block. The kernel checks that each run leaves its error on
the data block (`Q15.input_frame`); the test `Q15.inSynOK` that the outcomes read by the rule
`Q15.ruleEC` are the syndromes `Q15.synIn` of the error is decided in five pieces.

## Main definitions

* `FTQCLean.Tower.Hamming.Q15.synIn`: the outcomes read by the rule from an input error.
* `FTQCLean.Tower.Hamming.Q15.runI`: the fault-free run from a basis error.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-- A word on the qubits of the block, read on the fifteen qubits of `Q_4`. -/
def toQ : (Fin (blockLen 4) → F2) →+ (Fin 15 → F2) where
  toFun v := v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The outcomes read by the rule from an input error `e` without faults: the syndrome of its
`X` part on the first syndrome block and the syndrome of its `Z` part on the second. -/
def synIn (e : Symp (Fin (blockLen 4)) F2) : ECSyn :=
  (hmat *ᵥ toQ (Symp.x e), 0, 0, hmat *ᵥ toQ (Symp.z e), 0, 0)

/-- `Q15.synIn` as an additive map. -/
def synInHom : Symp (Fin (blockLen 4)) F2 →+ ECSyn where
  toFun := synIn
  map_zero' := by simp [synIn]
  map_add' e e' := by simp [synIn, mulVec_add]

/-- The numbers of the basis errors of the input block. -/
def encI : Fin (blockLen 4) ⊕ Fin (blockLen 4) → ℕ × ℕ
  | .inl j => (2 ^ j.val, 0)
  | .inr j => (0, 2 ^ j.val)

/-- The fault-free run of error correction from a basis error of the input block. -/
def runI (i : Fin (blockLen 4) ⊕ Fin (blockLen 4)) : (ℕ × ℕ) × List Bool :=
  run (pairs (ecList 4) fun _ => (0, 0)) (encI i)

theorem extendInl_single : ∀ i : Fin (blockLen 4) ⊕ Fin (blockLen 4),
    (extendInl (Pi.single i 1 : Symp (Fin (blockLen 4)) F2) :
      Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) = (ecNum 4 hn).dec (encI i) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The kernel check of the basis errors of the input block**: the fault-free run leaves the
data error unchanged. -/
theorem input_frame : ∀ i : Fin (blockLen 4) ⊕ Fin (blockLen 4),
    restrictInl ((ecNum 4 hn).dec (runI i).1) = (Pi.single i 1 : Symp (Fin (blockLen 4)) F2) := by
  decide +kernel

/-- The test of the basis errors `X_j` and `Z_j` of the input block: the outcomes read by the
rule from the fault-free run are the syndromes of the error. -/
def inSynOK (j : Fin (blockLen 4)) : Bool :=
  decide (synEL (ecList 4) (fun m => F2.ofBool ((runI (.inl j)).2.reverse.getD m.val false)) =
      synIn (Pi.single (.inl j) 1)) &&
    decide (synEL (ecList 4) (fun m => F2.ofBool ((runI (.inr j)).2.reverse.getD m.val false)) =
      synIn (Pi.single (.inr j) 1))

/-- The pieces of the list of qubits checked by `Q15.inSynOK`. -/
def inPiece (k : ℕ) : List (Fin (blockLen 4)) := ((List.finRange (blockLen 4)).drop (3 * k)).take 3

theorem finRange_eq_pieces :
    List.finRange (blockLen 4) = inPiece 0 ++ inPiece 1 ++ inPiece 2 ++ inPiece 3 ++ inPiece 4 := by
  decide

end FTQCLean.Tower.Hamming.Q15
