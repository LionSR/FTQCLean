/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Lookup

/-!
# Flag error correction for Shor's nine-qubit code

Shor's code `[[9, 1, 3]]` has six weight-two `Z`-type generators `Z Z` within each block of three
qubits and two weight-six `X`-type generators on adjacent blocks. Each generator is measured by a
flagged circuit with six controlled gates; the weight-two generators use four idle gates on other
qubits. Qubit `(b, i)` is qubit `i` of block `b`. The `X`-type circuits interleave the two blocks
(qubits `(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (1, 2)`, and similarly for blocks `1` and `2`):
in the natural order, a flagged error `X X` on the last two qubits of a block has the syndrome of
the single error `X` on the first qubit, and the two differ by a logical operator. With the
interleaved order, flag error correction with repeated syndromes (`PauliFrame.flagFTEC`) and the
lookup decoder is fault tolerant for one fault, although the code is degenerate.

## Main statements

* `PauliFrame.FlagShor.shorFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for `t = 1`.

Sources: P. W. Shor, *Scheme for reducing decoherence in quantum computer memory*, Phys. Rev. A
52, R2493 (1995); R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagShor

/-- The data qubits of the gates of each generator, in the order of the gates. -/
def posL : Fin 8 → Fin 6 → Fin 3 × Fin 3 :=
  ![![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)],
    ![(0, 1), (0, 2), (0, 0), (1, 0), (1, 1), (1, 2)],
    ![(1, 0), (1, 1), (0, 0), (0, 1), (0, 2), (1, 2)],
    ![(1, 1), (1, 2), (0, 0), (0, 1), (0, 2), (1, 0)],
    ![(2, 0), (2, 1), (0, 0), (0, 1), (0, 2), (1, 0)],
    ![(2, 1), (2, 2), (0, 0), (0, 1), (0, 2), (1, 0)],
    ![(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (1, 2)],
    ![(1, 0), (1, 1), (2, 0), (1, 2), (2, 1), (2, 2)]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 8 → Symp (Fin 6) F2 :=
  ![Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 0 ![1, 1, 0, 0, 0, 0],
    Symp.mk 1 0,
    Symp.mk 1 0]

/-- The flagged circuit of generator `j mod 8`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 3 × Fin 3) 6 :=
  ⟨posL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the code.** -/
def shorV : Submodule F2 (Symp (Fin 3 × Fin 3) F2) := circSpan circ 8

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 8 → F2) :=
  [![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0]]

theorem comm : ∀ i j : Fin 8, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin 3 × Fin 3) (a b a' b' : F2),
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
noncomputable def shorFTEC :
    ECGadget (Fin 3 × Fin 3) (FlagRounds (Fin 3 × Fin 3) fun _ => FLoc 6 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 8
    (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet)

/-- **Shor's code has a fault-tolerant error-correction gadget with two ancilla qubits per
generator measurement**: ECRP and ECCP for `t = 1`. -/
theorem shorFTEC_isFTEC : shorFTEC.IsFTEC shorV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 8 comm cs dist_single dist_flag

end FlagShor

end PauliFrame

