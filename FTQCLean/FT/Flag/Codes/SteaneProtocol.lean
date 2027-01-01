/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# A fault-tolerant protocol for the Steane code with flag error correction

The Steane code `Steane713.code` of the library is the CSS code of the dual of the Hamming code
`Hamming743.code`, whose check matrix has the rows `{0, 1, 2, 3}`, `{0, 1, 4, 5}` and
`{0, 2, 4, 6}`; this labelling differs from that of `FTQCLean.FT.Flag.Codes.LocationSteane` by a
permutation of the qubits. This file measures the six generators (`X`-type rows `j < 3`, `Z`-type
rows `3 ≤ j`) with flagged circuits in the order of the rows, decodes with the lookup decoder,
identifies the stabilizer space with that of `Steane713.code`, and builds the protocol of Theorem
13.3 for `t = 1` with flag error correction, its locations and Theorem 14.6 for it. Single-qubit
errors and the flagged errors of each generator have distinct syndromes, so the list of stabilizers
`cs` is just `0`.

## Main statements

* `PauliFrame.FlagSteaneCode.steaneCodeFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for
  `t = 1`.
* `PauliFrame.FlagSteaneCode.hat_code`: the stabilizer space of `Steane713.code` is that of the
  flag gadget.
* `PauliFrame.FlagSteaneCode.steaneProtocol`, `PauliFrame.FlagSteaneCode.steaneLocations`,
  `PauliFrame.FlagSteaneCode.steaneProtocol_levelReduces`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagSteaneCode

/-- The data qubits of the gates of each generator, in the order of the gates. -/
def posL : Fin 6 → Fin 4 → Fin 7 :=
  ![![0, 1, 2, 3],
    ![0, 1, 4, 5],
    ![0, 2, 4, 6],
    ![0, 1, 2, 3],
    ![0, 1, 4, 5],
    ![0, 2, 4, 6]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 6 → Symp (Fin 4) F2 :=
  ![Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 1]

/-- The flagged circuit of generator `j mod 6`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 7) 4 :=
  ⟨posL ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the code.** -/
def steaneCodeV : Submodule F2 (Symp (Fin 7) F2) := circSpan circ 6

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 6 → F2) :=
  [![0, 0, 0, 0, 0, 0]]

theorem comm : ∀ i j : Fin 6, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin 7) (a b a' b' : F2),
    syn (fun j : Fin 6 => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin 6 => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

theorem dist_flag : ∀ j : Fin 6,
    (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 6 => (circ j).pauli) g = syn (fun j : Fin 6 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

/-- **Flag error correction with repeated syndromes and the lookup decoder.** -/
noncomputable def steaneCodeFTEC :
    ECGadget (Fin 7) (FlagRounds (Fin 7) fun _ => FLoc 4 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 6
    (flagLookup (fun j => (circ j).pauli) 6 fun j => (circ j).hookSet)

/-- **Flag error correction for `Steane713.code` is fault tolerant**: ECRP and ECCP for
`t = 1`. -/
theorem steaneCodeFTEC_isFTEC : steaneCodeFTEC.IsFTEC steaneCodeV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 6 comm cs dist_single dist_flag

/-! ### The stabilizer space of `Steane713.code` -/

open Steane713

/-- The rows of a check matrix lie in the dual of the code it defines. -/
theorem row_mem_dual_ofCheck {κ ι : Type*} [Fintype ι] (H : Matrix κ ι F2) (i : κ) :
    H.row i ∈ (LinearCode.ofCheck H).dual := by
  rw [LinearCode.mem_dual]
  intro x hx
  rw [dotProduct_comm]
  exact congrFun (LinearCode.mem_ofCheck.1 hx) i

/-- Each generator is a row of the Hamming check matrix, as an `X`- or a `Z`-type operator. -/
theorem pauli_eq : ∀ j : Fin 6, ∃ i : Fin 3,
    (circ j).pauli = Symp.mk (Hamming743.checkMatrix.row i) 0 ∨
      (circ j).pauli = Symp.mk 0 (Hamming743.checkMatrix.row i) := by
  decide +kernel

theorem circSpan_le_hat : steaneCodeV ≤ Steane713.code.hat := by
  rw [steaneCodeV, circSpan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hd : ∀ i, Hamming743.checkMatrix.row i ∈ Hamming743.code.dual :=
    row_mem_dual_ofCheck Hamming743.checkMatrix
  rw [SetLike.mem_coe, Steane713.code, CSSCode.mem_hat_toStabCode, Steane713.css,
    CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z]
  obtain ⟨i, h | h⟩ := pauli_eq j <;> simp only [h, Symp.x_mk, Symp.z_mk]
  · exact ⟨hd i, Submodule.zero_mem _⟩
  · exact ⟨Submodule.zero_mem _, hd i⟩

/-- The six generators are linearly independent. -/
theorem linearIndependent_pauli : LinearIndependent F2 fun j : Fin 6 => (circ j).pauli := by
  rw [Fintype.linearIndependent_iff]
  decide +kernel

/-- **The stabilizer space of `Steane713.code` is that of the flag gadget.** -/
theorem hat_code : Steane713.code.hat = steaneCodeV := by
  refine (Submodule.eq_of_le_of_finrank_eq circSpan_le_hat ?_).symm
  rw [steaneCodeV, circSpan, finrank_span_eq_card linearIndependent_pauli, Fintype.card_fin]
  exact rank_code.symm

/-! ### The protocol -/

/-- **The protocol of Theorem 13.3 for the Steane code with flag error correction.** -/
noncomputable def steaneProtocol : FTProtocol Steane713.code logicalFrame 1 :=
  flagProtocol logicalFrame distGE_code 0 (by norm_num) circ 6 hat_code.symm cs dist_single
    dist_flag

theorem steaneProtocol_ec : steaneProtocol.ec = steaneCodeFTEC := rfl

/-- **The locations of the protocol for the Steane code with flag error correction.** -/
noncomputable def steaneLocations :
    steaneProtocol.Locations (FlagLe (Fin 7) 6 4)
      (VerPrepLoc (Fin 7) ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1)
      (VerLg (Fin 7) ((1 + 1) * (1 + 1)) (cliffGenBound Steane713.code) 1)
      (VerLm (Fin 7) ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1) :=
  flagLocations logicalFrame distGE_code 0 (by norm_num) circ 6 hat_code.symm cs dist_single
    dist_flag

set_option synthInstance.maxSize 2000 in
/-- **Theorem 14.6 for the protocol for the Steane code with flag error correction.** -/
theorem steaneProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel (Fin 1))
    (hdet : (steaneProtocol.toLocated distGE_code steaneLocations).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((steaneProtocol.toLocated distGE_code steaneLocations).ftCircuit c hdet)
      ((steaneProtocol.toLocated distGE_code steaneLocations).logCircuit c) q
      ((flagExRecSize Steane713.code logicalFrame 6 4).choose (1 + 1) * q ^ (1 + 1)) :=
  steaneProtocol.levelReduces distGE_code steaneLocations c hdet I
    (exRecSizeLE_flag logicalFrame 6 4) hq

end FlagSteaneCode

end PauliFrame

