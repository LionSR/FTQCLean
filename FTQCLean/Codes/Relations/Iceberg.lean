/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.Codes.Bounds.QuantumSaturation
import FTQCLean.Classical.Bounds.Singleton
import FTQCLean.Stabilizer.Qudit.Prime

/-!
# Relations of the iceberg codes

The iceberg code on `2m` qubits has both stabilizer classical codes equal to the repetition code
`span {1}` of length `2m`; its logical operators are the even-weight vectors, the dual of that
repetition code, which is the parity-check code. This file records:

* the stabilizer classical codes of the iceberg code are the repetition code, and their duals are
  the parity-check code;
* the `[[4, 2, 2]]` code is the iceberg code with `m = 2`;
* every iceberg code with `m ≥ 2` is quantum MDS;
* the `[[3, 1, 2]]_3` qutrit code is quantum MDS.
-/

namespace CodeRelations

open Module

/-- **The stabilizer classical code `C_X` of the iceberg code is the repetition code**
of length `2m`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/iceberg>,
<https://errorcorrectionzoo.org/c/repetition> -/
theorem iceberg_C_X_eq_repetitionCode (m : ℕ) :
    (Zoo.Iceberg.css m).C_X = LinearCode.repetitionCode F2 (Fin (2 * m)) :=
  rfl

/-- The stabilizer classical code `C_Z` of the iceberg code is the repetition code. -/
theorem iceberg_C_Z_eq_repetitionCode (m : ℕ) :
    (Zoo.Iceberg.css m).C_Z = LinearCode.repetitionCode F2 (Fin (2 * m)) :=
  rfl

/-- **The logical `X` vectors of the iceberg code form the parity-check code**: the dual of
`C_Z` is the dual of the repetition code, the even-weight code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/iceberg>,
<https://errorcorrectionzoo.org/c/parity_check> -/
theorem iceberg_C_Z_dual_eq_parityCheck (m : ℕ) :
    (Zoo.Iceberg.css m).C_Z.dual = (LinearCode.repetitionCode F2 (Fin (2 * m))).dual :=
  rfl

/-- **The `[[4, 2, 2]]` code is the iceberg code with `m = 2`**, as CSS codes.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_4_2_2>,
<https://errorcorrectionzoo.org/c/iceberg> -/
theorem code422_css_eq_iceberg : Code422.css = Zoo.Iceberg.css 2 := by
  have h : Code422.classicalCode = Zoo.Iceberg.classicalCode 2 :=
    Code422.classicalCode_eq_span
  unfold Code422.css Zoo.Iceberg.css
  congr 1

/-- The `[[4, 2, 2]]` stabilizer is the iceberg stabilizer with `m = 2`. -/
theorem code422_eq_iceberg : Code422.code = Zoo.Iceberg.code 2 := by
  rw [Code422.code, Zoo.Iceberg.code, code422_css_eq_iceberg]

/-- **Every iceberg code `[[2m, 2m - 2, 2]]` with `m ≥ 2` is quantum MDS**:
`(2m - 2) + 2 (2 - 1) = 2m`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/iceberg>,
<https://errorcorrectionzoo.org/c/quantum_mds> -/
theorem iceberg_isQuantumMDS {m : ℕ} (hm : 2 ≤ m) : (Zoo.Iceberg.code m).IsQuantumMDS := by
  have hk := Zoo.Iceberg.numLogical_code (m := m) (by omega)
  refine ⟨by omega, 1, ?_, ?_⟩
  · exact StabCode.le_distance_iff.1 (Zoo.Iceberg.distance_code hm).ge
  · rw [hk, Fintype.card_fin]
    omega

/-- **The `[[3, 1, 2]]_3` qutrit code is quantum MDS**: `3 · 3 ^ 2 = 3 ^ 3`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_3_1_2>,
<https://errorcorrectionzoo.org/c/quantum_mds> -/
theorem qutrit312_isQuantumMDS :
    QCode.IsQuantumMDS (ι := Fin 3) (α := ZMod 3) Qutrit312.code.codeSpace := by
  refine ⟨by rw [Qutrit312.finrank_codeSpace]; omega, 1,
    QuditStabCode.distGE_codeSpace_iff.2 Qutrit312.distGE_code, ?_⟩
  rw [Qutrit312.finrank_codeSpace, ZMod.card, Fintype.card_fin]
  norm_num

end CodeRelations
