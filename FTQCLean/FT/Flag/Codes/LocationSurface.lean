/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Lookup

/-!
# Flag error correction for the distance-three rotated surface code

The rotated surface code of distance three on the `3 × 3` grid (qubit `3 * row + col`) has four
`X`-type generators (two of weight four, two of weight two on the left and right boundaries) and
four `Z`-type generators. Each generator is measured by a flagged circuit with four controlled
gates; the weight-two generators use two idle gates on other qubits. With the gates in the order
listed below, the flagged errors of each generator are distinguishable up to stabilizers, and flag
error correction with repeated syndromes (`PauliFrame.flagFTEC`) and the lookup decoder is fault
tolerant for one fault.

## Main statements

* `PauliFrame.FlagSurface.surfaceFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for `t = 1`.

Source: C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, Section IV.
-/

namespace PauliFrame

namespace FlagSurface

/-- The data qubits of the gates of each generator: four plaquettes and four boundary checks. -/
def posL : Fin 8 → Fin 4 → Fin 9 :=
  ![![0, 1, 3, 4], ![4, 5, 7, 8], ![2, 5, 0, 1], ![3, 6, 0, 1],
    ![1, 2, 4, 5], ![3, 4, 6, 7], ![0, 1, 2, 3], ![7, 8, 0, 1]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 8 → Symp (Fin 4) F2 :=
  ![Symp.mk 1 0, Symp.mk 1 0, Symp.mk ![1, 1, 0, 0] 0, Symp.mk ![1, 1, 0, 0] 0,
    Symp.mk 0 1, Symp.mk 0 1, Symp.mk 0 ![1, 1, 0, 0], Symp.mk 0 ![1, 1, 0, 0]]

/-- The flagged circuit of generator `j mod 8`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 9) 4 :=
  ⟨posL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the distance-three rotated surface code.** -/
def surfaceV : Submodule F2 (Symp (Fin 9) F2) := circSpan circ 8

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 8 → F2) :=
  [![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]]

theorem comm : ∀ i j : Fin 8, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin 9) (a b a' b' : F2),
    syn (fun j : Fin 8 => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin 8 => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

theorem dist_flag : ∀ j : Fin 8,
    (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 8 => (circ j).pauli) g = syn (fun j : Fin 8 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

/-- **Flag error correction for the distance-three rotated surface code.** -/
noncomputable def surfaceFTEC : ECGadget (Fin 9) (FlagRounds (Fin 9) fun _ => FLoc 4 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 8
    (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet)

/-- **The distance-three rotated surface code has a fault-tolerant error-correction gadget with
two ancilla qubits per generator measurement**: ECRP and ECCP for `t = 1`. -/
theorem surfaceFTEC_isFTEC : surfaceFTEC.IsFTEC surfaceV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 8 comm cs dist_single dist_flag

end FlagSurface

end PauliFrame
