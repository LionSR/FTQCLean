/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Relations.Classical
import FTQCLean.Codes.Quantum.Hamming.Binary
import FTQCLean.FT.Tower.Codes.Hamming.Q15Code

/-!
# Relations between Hamming-type codes recorded in the Error Correction Zoo

The simplex and Hamming codes, the quantum Hamming codes (`BinaryHamming.css`), the Steane code
and the `[[15, 7, 3]]` and `[[15, 1, 3]]` codes, related to one another and to the (punctured)
Reed-Muller families as the Error Correction Zoo records. Codes on other coordinates are
compared through `LinearCode.restrict` and `CSSCode.reindex` along bijections; shortening at the
point `0` is written as in `FTQCLean.Codes.Relations.Classical`.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `simplex`,
`reed_muller`, `hamming`, `hamming743`, `hamming844`, `quantum_hamming_css`,
`quantum_reed_muller`, `stab_15_7_3`, `stab_15_1_3`, `stab_16_6_4`.

## Main statements

* `CodeRelations.simplex_eq_puncturedReedMullerEven_one`: the simplex code is the punctured
  first-order Reed-Muller code without constants.
* `CodeRelations.hamming743_eq_restrict_binaryHammingCode`: the `[7, 4, 3]` code is the binary
  Hamming code with three checks, relabelled.
* `CodeRelations.hamming743_eq_restrict_extendedHamming844`: puncturing the `[8, 4, 4]`
  extended Hamming code at one coordinate gives the `[7, 4, 3]` code.
* `CodeRelations.css_eq_puncturedQuantumReedMuller`: the quantum Hamming code with `r` checks
  is the punctured quantum Reed-Muller code `QRM*(1, 1, r)`.
* `CodeRelations.css_four_eq_shortened`: the `[[15, 7, 3]]` code is the shortening of the
  `[[16, 6, 4]]` code `QRM(1, 1, 4)` at one qubit.
* `CodeRelations.qrm15_C_X_eq`, `CodeRelations.css_four_C_Z_le_qrm15`,
  `CodeRelations.q15_gaugeFix_qrm15`: the `[[15, 1, 3]]` code is a gauge fixing of the
  `[[15, 7, 3]]` code (same `X` stabilizers, more `Z` stabilizers).
-/

open Module

namespace CodeRelations

/-! ### Simplex and Hamming codes -/

/-- **Simplex codes are punctured first-order Reed-Muller codes**: the simplex code with `r`
rows is the span of the punctured monomials of degree one, `R*(1, r)` without the all-ones word.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/reed_muller> ~
<https://errorcorrectionzoo.org/c/simplex> -/
theorem simplex_eq_puncturedReedMullerEven_one (r : ℕ) :
    BinaryHamming.simplex r = puncturedReedMullerEven 1 r := by
  rw [puncturedReedMullerEven_one_eq_dual_binaryHammingCode, ← BinaryHamming.dual_simplex,
    LinearCode.dual_dual]

/-- **The `[7, 4, 3]` code is the binary Hamming code with three checks**, with the coordinates
numbered along the columns of its parity-check matrix (`BinaryHamming.steaneEquiv`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> ⊂
<https://errorcorrectionzoo.org/c/hamming> -/
theorem hamming743_eq_restrict_binaryHammingCode :
    Hamming743.code =
      LinearCode.restrict BinaryHamming.steaneEquiv (binaryHammingCode (Fin 3)) := by
  have h := congrArg CSSCode.C_X BinaryHamming.reindex_css_three
  have hd : Hamming743.code.dual =
      LinearCode.restrict BinaryHamming.steaneEquiv (BinaryHamming.simplex 3) := by
    have h' : ((BinaryHamming.css 3 le_rfl).reindex BinaryHamming.steaneEquiv.symm).C_X =
        LinearCode.restrict BinaryHamming.steaneEquiv (BinaryHamming.simplex 3) := by
      change (BinaryHamming.simplex 3).comap _ = _
      rw [comap_funCongrLeft_eq_restrict, Equiv.symm_symm]
    rw [← h', h]
    rfl
  rw [← LinearCode.dual_dual Hamming743.code, hd, dual_restrict_equiv,
    BinaryHamming.dual_simplex]

/-- **Puncturing the `[8, 4, 4]` extended Hamming code gives the `[7, 4, 3]` code.** Deleting
the coordinate `0` (the point `0` of `R(1, 3)`) of `ExtendedHamming844.code` and numbering the
seven remaining coordinates along the columns of the parity-check matrix of the `[7, 4, 3]` code
gives `Hamming743.code`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> ~
<https://errorcorrectionzoo.org/c/hamming844> -/
theorem hamming743_eq_restrict_extendedHamming844 :
    Hamming743.code = LinearCode.restrict
      (fun j => (ReedMuller.bookPoint 3).symm (BinaryHamming.steaneEquiv j).val)
      ExtendedHamming844.code := by
  rw [← ExtendedHamming844.restrict_reedMuller, restrict_restrict,
    hamming743_eq_restrict_binaryHammingCode, binaryHammingCode_eq_puncturedReedMuller 1,
    puncturedReedMuller, restrict_restrict]
  congr 1
  funext j
  simp

/-! ### Quantum Hamming codes are punctured quantum Reed-Muller codes -/

/-- **Quantum Hamming codes are punctured quantum Reed-Muller codes**: the quantum Hamming
code with `r ≥ 3` checks is `QRM*(1, 1, r)`, both of its stabilizer codes being the simplex
code `R*(1, r)` without constants.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_hamming_css> ⊂
<https://errorcorrectionzoo.org/c/quantum_reed_muller> -/
theorem css_eq_puncturedQuantumReedMuller (r : ℕ) (hr : 3 ≤ r) :
    BinaryHamming.css r hr = puncturedQuantumReedMuller 1 1 r (by omega) :=
  CSSCode.ext (simplex_eq_puncturedReedMullerEven_one r) (simplex_eq_puncturedReedMullerEven_one r)

/-- **The `[[15, 7, 3]]` code is the shortened `[[16, 6, 4]]` code.** Both stabilizer codes of
the quantum Hamming code with four checks are those of `QRM(1, 1, 4)` shortened at the
qubit `0`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_7_3> ~
<https://errorcorrectionzoo.org/c/stab_16_6_4> -/
theorem css_four_eq_shortened :
    (BinaryHamming.css 4 (by norm_num)).C_X = LinearCode.restrict Subtype.val
        (quantumReedMuller_1_1_4.C_X ⊓ LinearMap.ker (LinearMap.proj 0)) ∧
      (BinaryHamming.css 4 (by norm_num)).C_Z = LinearCode.restrict Subtype.val
        (quantumReedMuller_1_1_4.C_Z ⊓ LinearMap.ker (LinearMap.proj 0)) := by
  rw [css_eq_puncturedQuantumReedMuller]
  exact ⟨puncturedReedMullerEven_eq_shortened 1 4, puncturedReedMullerEven_eq_shortened 1 4⟩

/-! ### The `[[15, 1, 3]]` code as a gauge fixing of the `[[15, 7, 3]]` code -/

/-- The `X` stabilizers of the `[[15, 1, 3]]` code are those of the `[[15, 7, 3]]` quantum
Hamming code. -/
theorem qrm15_C_X_eq : QRM15.C_X = (BinaryHamming.css 4 (by norm_num)).C_X := by
  rw [css_eq_puncturedQuantumReedMuller]
  rfl

/-- **The `[[15, 1, 3]]` code is a gauge fixing of the `[[15, 7, 3]]` code**: it has the same
`X` stabilizers (`qrm15_C_X_eq`) and its `Z` stabilizers contain those of the quantum Hamming
code, so six logical qubits of the latter are fixed by turning their `Z` logicals into
stabilizers.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_1_3> ~
<https://errorcorrectionzoo.org/c/stab_15_7_3> -/
theorem css_four_C_Z_le_qrm15 : (BinaryHamming.css 4 (by norm_num)).C_Z ≤ QRM15.C_Z := by
  rw [css_eq_puncturedQuantumReedMuller]
  exact Submodule.span_mono (Set.image_mono fun _ hS => ⟨hS.1, hS.2.trans (by norm_num)⟩)

/-- The gauge-fixing relation on the qubits `Fin 15` of `FTQCLean.Tower.Hamming.Q15.code`. -/
theorem q15_gaugeFix_qrm15 :
    (QRM15.reindex FTQCLean.Tower.Hamming.Q15.equiv.symm).C_X =
        FTQCLean.Tower.Hamming.Q15.code.C_X ∧
      FTQCLean.Tower.Hamming.Q15.code.C_Z ≤
        (QRM15.reindex FTQCLean.Tower.Hamming.Q15.equiv.symm).C_Z := by
  refine ⟨?_, Submodule.comap_mono css_four_C_Z_le_qrm15⟩
  change QRM15.C_X.comap _ = (BinaryHamming.css 4 _).C_X.comap _
  rw [qrm15_C_X_eq]

end CodeRelations
