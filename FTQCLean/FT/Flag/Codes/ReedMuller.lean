/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Lookup

/-!
# Flag error correction for the quantum Reed–Muller code

The quantum Reed–Muller code `[[15, 1, 3]]` has four weight-eight `X`-type generators (the rows
of the Hamming matrix `H₄`, qubit `q` carrying the label `q + 1` in binary) and ten `Z`-type
generators: the same four rows and their six pairwise intersections of weight four. Each generator
is measured by a flagged circuit with eight controlled gates; the weight-four generators use four
idle gates on other qubits, whose order matters: an idle gate whose qubit completes a weight-two
flagged error to a logical operator must come last. With the orders below, flag error correction
with repeated syndromes (`PauliFrame.flagFTEC`) and the lookup decoder is fault tolerant for one
fault. The code has a transversal `T` gate, so this gadget is the error-correction step of
fault-tolerant magic-state distillation and code-switching schemes.

## Main statements

* `PauliFrame.FlagReedMuller.rmFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for `t = 1`.

Sources: E. Knill, R. Laflamme and W. Zurek, *Threshold accuracy for quantum computation*,
arXiv:quant-ph/9610011; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagReedMuller

/-- The data qubits of the gates of each generator, in the order of the gates. -/
def posL : Fin 14 → Fin 8 → Fin 15 :=
  ![![0, 2, 4, 6, 8, 10, 12, 14],
    ![1, 2, 5, 6, 9, 10, 13, 14],
    ![3, 4, 5, 6, 11, 12, 13, 14],
    ![7, 8, 9, 10, 11, 12, 13, 14],
    ![0, 2, 4, 6, 8, 10, 12, 14],
    ![1, 2, 5, 6, 9, 10, 13, 14],
    ![3, 4, 5, 6, 11, 12, 13, 14],
    ![7, 8, 9, 10, 11, 12, 13, 14],
    ![2, 6, 10, 14, 0, 1, 4, 3],
    ![4, 6, 12, 14, 0, 2, 3, 1],
    ![8, 10, 12, 14, 0, 2, 3, 1],
    ![5, 6, 13, 14, 1, 2, 3, 0],
    ![9, 10, 13, 14, 1, 2, 3, 0],
    ![11, 12, 13, 14, 1, 2, 3, 0]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 14 → Symp (Fin 8) F2 :=
  ![Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 1, 1, 0, 0, 0, 0]]

/-- The flagged circuit of generator `j mod 14`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 15) 8 :=
  ⟨posL ⟨j % 14, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 14, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the code.** -/
def rmV : Submodule F2 (Symp (Fin 15) F2) := circSpan circ 14

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 14 → F2) :=
  [![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]]

theorem comm : ∀ i j : Fin 14, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin 15) (a b a' b' : F2),
    syn (fun j : Fin 14 => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin 14 => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

theorem dist_flag : ∀ j : Fin 14,
    (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 14 => (circ j).pauli) g = syn (fun j : Fin 14 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

/-- **Flag error correction with repeated syndromes and the lookup decoder.** -/
noncomputable def rmFTEC :
    ECGadget (Fin 15) (FlagRounds (Fin 15) fun _ => FLoc 8 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 14
    (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet)

/-- **The `[[15, 1, 3]]` Reed–Muller code has a fault-tolerant error-correction gadget with two
ancilla qubits per generator measurement**: ECRP and ECCP for `t = 1`. -/
theorem rmFTEC_isFTEC : rmFTEC.IsFTEC rmV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 14 comm cs dist_single dist_flag

end FlagReedMuller

end PauliFrame

