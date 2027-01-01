/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.FT.Flag.Codes.ShorProtocol
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes

/-!
# A fault-tolerant protocol for the rotated surface code with flag error correction

The rotated surface code `rotatedSurfaceCode 1` of the library is the distance-three member of
the family `[[(2m + 1)², 1, 2m + 1]]` on the grid `Fin 3 × Fin 3`: two weight-four and two
weight-two `X`-type checks (the rows of `rotHX 1`) and as many `Z`-type checks (the rows of
`rotHZ 1`). Each check is measured by a flagged circuit with four controlled gates, the weight-two
checks with two idle gates on other qubits. This file decodes with the lookup decoder, identifies
the stabilizer space with that of the code, and builds the protocol of Theorem 13.3 for `t = 1`
with flag error correction, its locations and Theorem 14.6 for it.

## Main statements

* `PauliFrame.FlagRotatedSurface.rotFTEC_isFTEC`: the gadget satisfies ECRP and ECCP for
  `t = 1`.
* `PauliFrame.FlagRotatedSurface.logicalFrame`: the logical frame `X` on column `0`, `Z` on row
  `0`.
* `PauliFrame.FlagRotatedSurface.hat_code`: the stabilizer space of the code is that of the flag
  gadget.
* `PauliFrame.FlagRotatedSurface.rotProtocol`, `PauliFrame.FlagRotatedSurface.rotLocations`,
  `PauliFrame.FlagRotatedSurface.rotProtocol_levelReduces`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction
with arbitrary distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

namespace PauliFrame

namespace FlagRotatedSurface

/-- The data qubits of the gates of each generator, in the order of the gates. -/
def posL : Fin 8 → Fin 4 → Fin (2 * 1 + 1) × Fin (2 * 1 + 1) :=
  ![![(0, 1), (0, 2), (0, 0), (1, 0)],
    ![(0, 0), (0, 1), (1, 0), (1, 1)],
    ![(1, 1), (1, 2), (2, 1), (2, 2)],
    ![(2, 0), (2, 1), (0, 0), (0, 1)],
    ![(0, 0), (1, 0), (0, 1), (0, 2)],
    ![(1, 0), (1, 1), (2, 0), (2, 1)],
    ![(0, 1), (0, 2), (1, 1), (1, 2)],
    ![(1, 2), (2, 2), (0, 0), (0, 1)]]

theorem posL_injective : ∀ j, Function.Injective (posL j) := by
  decide

/-- The single-qubit Paulis applied by the gates. -/
def ctrlL : Fin 8 → Symp (Fin 4) F2 :=
  ![Symp.mk ![1, 1, 0, 0] 0,
    Symp.mk 1 0,
    Symp.mk 1 0,
    Symp.mk ![1, 1, 0, 0] 0,
    Symp.mk 0 ![1, 1, 0, 0],
    Symp.mk 0 1,
    Symp.mk 0 1,
    Symp.mk 0 ![1, 1, 0, 0]]

/-- The flagged circuit of generator `j mod 8`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 4 :=
  ⟨posL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, posL_injective _,
    ctrlL ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩⟩

/-- **The stabilizer space of the code.** -/
def rotV : Submodule F2 (Symp (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) F2) := circSpan circ 8

/-- The stabilizers by which errors with the same syndrome may differ. -/
def cs : List (Fin 8 → F2) :=
  [![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0]]

theorem comm : ∀ i j : Fin 8, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) (a b a' b' : F2),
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
noncomputable def rotFTEC :
    ECGadget (Fin (2 * 1 + 1) × Fin (2 * 1 + 1))
      (FlagRounds (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) fun _ => FLoc 4 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 8
    (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet)

/-- **Flag error correction for the distance-three rotated surface code is fault tolerant**:
ECRP and ECCP for `t = 1`. -/
theorem rotFTEC_isFTEC : rotFTEC.IsFTEC rotV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 8 comm cs dist_single dist_flag

/-! ### The code, its logical frame and its stabilizer space -/

/-- The distance-three rotated surface code as a stabilizer code. -/
abbrev code : StabCode (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) := (rotatedSurfaceCode 1).toStabCode

theorem distGE_code : code.DistGE (2 * 1 + 1) :=
  StabCode.le_distance_iff.1 (rotatedSurfaceCode_distance 1).ge

theorem rotXLog_mem : rotXLog 1 ∈ (rotatedSurfaceCode 1).C_Z.dual := by
  rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem rotZLog_mem : rotZLog 1 ∈ (rotatedSurfaceCode 1).C_X.dual := by
  rw [rotatedSurfaceCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

/-- **A logical frame of the distance-three rotated surface code**: `X̄` on the qubits of column
`0`, `Z̄` on the qubits of row `0`. -/
def logicalFrame : code.LogicalFrame (Fin 1) where
  xbar _ := Pauli.ofX (rotXLog 1)
  zbar _ := Pauli.ofZ (rotZLog 1)
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 rotXLog_mem
  zbar_mem _ := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 rotZLog_mem
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, rotatedSurfaceCode_numLogical]

theorem checks_mem : ∀ i : Fin (2 * 1 + 2) × Fin 1 ⊕ Fin (2 * 1 + 2) × Fin 1,
    ∃ j : Fin 8, (CSSCode.checkGenerators (rotHX 1) (rotHZ 1) i).toSymp = (circ j).pauli := by
  decide +kernel

theorem circ_mem : ∀ j : Fin 8, ∃ i : Fin (2 * 1 + 2) × Fin 1 ⊕ Fin (2 * 1 + 2) × Fin 1,
    (circ j).pauli = (CSSCode.checkGenerators (rotHX 1) (rotHZ 1) i).toSymp := by
  decide +kernel

/-- **The stabilizer space of the rotated surface code is that of the flag gadget.** -/
theorem hat_code : code.hat = rotV :=
  (CSSCode.ofCheck_isGeneratedBy (rotHX 1) (rotHZ 1) (rotHX_mul_rotHZ_transpose 1)).hat_eq.trans
    (span_range_eq_of_forall_exists checks_mem circ_mem)

/-! ### The protocol -/

/-- **The protocol of Theorem 13.3 for the distance-three rotated surface code with flag error
correction.** -/
noncomputable def rotProtocol : FTProtocol code logicalFrame 1 :=
  flagProtocol logicalFrame distGE_code 0 (by norm_num) circ 8 hat_code.symm cs dist_single
    dist_flag

theorem rotProtocol_ec : rotProtocol.ec = rotFTEC := rfl

/-- **The locations of the protocol for the rotated surface code with flag error correction.** -/
noncomputable def rotLocations :
    rotProtocol.Locations (FlagLe (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 8 4)
      (VerPrepLoc (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ((1 + 1) * (1 + 1))
        (zeroGenCount logicalFrame) 1)
      (VerLg (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ((1 + 1) * (1 + 1)) (cliffGenBound code) 1)
      (VerLm (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ((1 + 1) * (1 + 1))
        (zeroGenCount logicalFrame) 1) :=
  flagLocations logicalFrame distGE_code 0 (by norm_num) circ 8 hat_code.symm cs dist_single
    dist_flag

set_option synthInstance.maxSize 2000 in
/-- **Theorem 14.6 for the protocol for the rotated surface code with flag error correction.** -/
theorem rotProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel (Fin 1))
    (hdet : (rotProtocol.toLocated distGE_code rotLocations).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((rotProtocol.toLocated distGE_code rotLocations).ftCircuit c hdet)
      ((rotProtocol.toLocated distGE_code rotLocations).logCircuit c) q
      ((flagExRecSize code logicalFrame 8 4).choose (1 + 1) * q ^ (1 + 1)) :=
  rotProtocol.levelReduces distGE_code rotLocations c hdet I
    (exRecSizeLE_flag logicalFrame 8 4) hq

end FlagRotatedSurface

end PauliFrame

