/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCSS
import FTQCLean.Codes.Quantum.Small

/-!
# Flag error correction of the Steane code with two ancillas

The Steane `[[7, 1, 3]]` code has three `X`-type and three `Z`-type checks of weight four, the
rows of the Hamming parity-check matrix. Measuring each with the flagged circuit of Chao and
Reichardt (one syndrome and one flag ancilla), in the order given by the rows, and running the
flag protocol corrects any single input error or fault. By
`PauliFrame.flagCircuitEC_isECCP_css` the order of the gates within each check does not matter.

## Main statements

* `PauliFrame.SteaneFlag.circuit`: the six flagged circuits.
* `PauliFrame.SteaneFlag.span_pauli`: their measured Paulis generate the Steane stabilizer.
* `PauliFrame.SteaneFlag.flagEC_isECCP`: the flag protocol on the Steane code satisfies ECCP for
  `t = 1`, with the minimum-weight decoder and the canonical flag decoders.
* `PauliFrame.SteaneFlag.flagEC_isECCP_circuits`: the same with the flagged circuits, flags
  ignored, as the unflagged extraction; no hypothesis remains.

Source: R. Chao, B. W. Reichardt, arXiv:1705.02329v1 (the Steane code with two
extra qubits).
-/

open Finset Matrix

namespace PauliFrame

namespace SteaneFlag

/-- The data qubits of the three Hamming checks, in gate order. -/
def supp : Fin 3 → Fin 4 → Fin 7 :=
  ![![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 2, 4, 6]]

theorem supp_injective (r : Fin 3) : Function.Injective (supp r) := by
  revert r; decide

/-- The flagged circuit of check `j`: `X` type for `j < 3`, `Z` type otherwise, on the
Hamming row `j mod 3`. -/
def circuit (j : ℕ) : FlagCircuit (Fin 7) 4 where
  pos := supp ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩
  pos_injective := supp_injective _
  ctrl := if j < 3 then Symp.mk 1 0 else Symp.mk 0 1

/-- The Steane generators: `X` on a Hamming row for `j < 3`, `Z` on a Hamming row for
`3 ≤ j < 6`. -/
def gen (j : Fin 6) : Symp (Fin 7) F2 :=
  if j.val < 3 then Symp.mk (Hamming743.checkMatrix.row ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩) 0
  else Symp.mk 0 (Hamming743.checkMatrix.row ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩)

theorem pauli_circuit (j : Fin 6) : (circuit j).pauli = gen j := by
  revert j; decide

theorem row_mem_dual (r : Fin 3) : Hamming743.checkMatrix.row r ∈ Hamming743.code.dual := by
  rw [Hamming743.dual_code]
  exact LinearCode.row_mem_ofGenerator _ r

theorem C_X_eq : Steane713.css.C_X = Hamming743.code.dual := by
  simp [Steane713.css]

theorem C_Z_eq : Steane713.css.C_Z = Hamming743.code.dual := by
  simp [Steane713.css]

theorem sum_row_eq (c : Fin 3 → F2) :
    c ᵥ* Hamming743.checkMatrix = ∑ i, c i • Hamming743.checkMatrix.row i := by
  funext k
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]

/-- The measured Paulis generate the Steane stabilizer. -/
theorem span_pauli :
    Submodule.span F2 (Set.range fun j : Fin 6 => (circuit j).pauli) = Steane713.code.hat := by
  simp_rw [pauli_circuit]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change gen j ∈ Steane713.css.toStabCode.hat
    rw [CSSCode.mem_hat_toStabCode, C_X_eq, C_Z_eq]
    unfold gen
    split_ifs <;> simp [row_mem_dual]
  · intro v hv
    change v ∈ Steane713.css.toStabCode.hat at hv
    rw [CSSCode.mem_hat_toStabCode, C_X_eq, C_Z_eq, Hamming743.dual_code,
      LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator] at hv
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hv
    have hv : v = ∑ i : Fin 3, c i • gen ⟨i, by omega⟩ +
        ∑ i : Fin 3, d i • gen ⟨i + 3, by omega⟩ := by
      have hg1 : ∀ i : Fin 3, gen ⟨i, by omega⟩ = Symp.mk (Hamming743.checkMatrix.row i) 0 := by
        decide
      have hg2 : ∀ i : Fin 3, gen ⟨i + 3, by omega⟩ =
          Symp.mk 0 (Hamming743.checkMatrix.row i) := by
        decide
      simp only [hg1, hg2]
      rw [← Symp.mk_x_z v, ← hc, ← hd, sum_row_eq, sum_row_eq]
      apply Symp.ext_xz <;> funext k <;>
        simp [Finset.sum_apply, Symp.x, Symp.z, Symp.mk]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩))

theorem distGE : DistGE Steane713.code.hat 3 :=
  StabCode.distGE_iff_frame.1 Steane713.distGE_code

/-- **Flag error correction of the Steane code with two ancillas** (Chao–Reichardt, ECCP with
`t = 1`): six flagged measurements, then on a trigger one unflagged extraction (by any step
gadgets that are ideal when fault-free), the minimum-weight decoder and the canonical flag
decoders. -/
theorem flagEC_isECCP {Φ : ℕ → Type*} {P : (j : ℕ) → StepGadget (Fin 7) (Φ j)}
    (hP : ∀ j, (P j).IsMeasStep (circuit j).pauli 0) :
    (flagEC 6 (fun j => (circuit j).gadget) P
      (minWeightSympDecoder fun j : Fin 6 => (circuit j).pauli)
      (fun i => flagDecoder (fun j : Fin 6 => (circuit j).pauli) (circuit i).hooks)).IsECCP
        Steane713.code.hat 1 :=
  flagCircuitEC_isECCP_css (StabCode.hat_le_dual _) Steane713.css.isCSSSplit circuit span_pauli
    distGE (fun _ _ => le_refl _ |>.trans (by norm_num))
    (fun j _ => by unfold circuit; split_ifs <;> simp) hP
    (isSympDecoder_minWeightSympDecoder _ 1)

/-- The same protocol with the flagged circuits, flags ignored, as the unflagged extraction:
no hypothesis remains. -/
theorem flagEC_isECCP_circuits :
    (flagEC 6 (fun j => (circuit j).gadget) (fun j => (circuit j).toStepGadget)
      (minWeightSympDecoder fun j : Fin 6 => (circuit j).pauli)
      (fun i => flagDecoder (fun j : Fin 6 => (circuit j).pauli) (circuit i).hooks)).IsECCP
        Steane713.code.hat 1 :=
  flagEC_isECCP fun j => (circuit j).toStepGadget_isMeasStep

end SteaneFlag

end PauliFrame
