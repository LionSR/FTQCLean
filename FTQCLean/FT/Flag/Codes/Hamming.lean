/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Lookup

/-!
# Flag error correction for the quantum Hamming code

The quantum Hamming code `[[15, 7, 3]]` is the CSS code of the classical Hamming code `[15, 11, 3]`
for both Pauli types: four weight-eight `X`-type and four weight-eight `Z`-type generators (the
rows of `H₄`, qubit `q` carrying the label `q + 1` in binary). It encodes seven logical qubits.
Chao and Reichardt observe that it admits flag error correction with two extra qubits; in the
natural order of the qubits, a flagged error of weight two has the syndrome of a single-qubit error
and the two differ by a logical operator, so the gates are reordered as below. With these orders,
flag error correction with repeated syndromes (`PauliFrame.flagFTEC`) and the lookup decoder is
fault tolerant for one fault.

This is the case `r = 4` of Chao and Reichardt's Claim 1 (Section 3.3 of arXiv:1705.02329),
which extracts the syndromes of every `[[2^r - 1, 2^r - 1 - 2r, 3]]` Hamming code fault tolerantly
with two extra qubits; the case `r = 3` is in `FTQCLean.FT.Flag.Codes.SteaneTwoAncillas`, and the
general case is not formalized.

## Main statements

* `PauliFrame.FlagHamming.hammingFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for `t = 1`.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagHamming

/-- The data qubits of the gates of each generator, in the order of the gates. -/
def posL : Fin 8 → Fin 8 → Fin 15 :=
  ![![0, 2, 4, 8, 6, 12, 10, 14],
    ![1, 2, 5, 9, 6, 13, 10, 14],
    ![3, 4, 5, 11, 6, 13, 12, 14],
    ![7, 8, 9, 11, 10, 13, 12, 14],
    ![0, 2, 4, 8, 6, 12, 10, 14],
    ![1, 2, 5, 9, 6, 13, 10, 14],
    ![3, 4, 5, 11, 6, 13, 12, 14],
    ![7, 8, 9, 11, 10, 13, 12, 14]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 8 → Symp (Fin 8) F2 :=
  ![Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 1]

/-- The flagged circuit of generator `j mod 8`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 15) 8 :=
  ⟨posL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the code.** -/
def hammingV : Submodule F2 (Symp (Fin 15) F2) := circSpan circ 8

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 8 → F2) :=
  [![0, 0, 0, 0, 0, 0, 0, 0]]

theorem comm : ∀ i j : Fin 8, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin 15) (a b a' b' : F2),
    syn (fun j : Fin 8 => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin 8 => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

theorem dist_flag : ∀ j : Fin 8,
    (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 8 => (circ j).pauli) g = syn (fun j : Fin 8 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

/-- **Flag error correction with repeated syndromes and the lookup decoder.** -/
noncomputable def hammingFTEC :
    ECGadget (Fin 15) (FlagRounds (Fin 15) fun _ => FLoc 8 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 8
    (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet)

/-- **The `[[15, 7, 3]]` Hamming code has a fault-tolerant error-correction gadget with two
ancilla qubits per generator measurement**: ECRP and ECCP for `t = 1` (Chao–Reichardt, Claim 1,
for `r = 4`). -/
theorem hammingFTEC_isFTEC : hammingFTEC.IsFTEC hammingV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 8 comm cs dist_single dist_flag

end FlagHamming

end PauliFrame

