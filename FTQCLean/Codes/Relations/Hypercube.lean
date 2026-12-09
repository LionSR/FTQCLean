/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Relations.Classical
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.PhantomCodes
import FTQCLean.Codes.PhantomPuncturedHypercube

/-!
# Relations between hypercube-type codes recorded in the Error Correction Zoo

The `[[4, 2, 2]]` and `[[8, 3, 2]]` codes are hypercube codes; the punctured hypercube codes are
the hypercube codes punctured and shortened at one qubit; and the stabilizers of these codes are
single parity-check, repetition, Hamming and extended Hamming codes. Codes on other qubits are
compared through `CSSCode.reindex` along bijections; shortening at the point `0` is written as
in `FTQCLean.Codes.Relations.Classical`.

This module does not import `FTQCLean.Codes.Quantum.BinaryHamming`: `CSSCode.LogicalBasis` is
declared both in `FTQCLean.Codes.PhantomCodes` and in
`FTQCLean.Stabilizer.InterleavedConcatenation`, so the two cannot be imported together. The
relation with the `[7, 4, 3]` code is therefore stated with `binaryHammingCode (Fin 3)`, which is
`Hamming743.code` relabelled (`CodeRelations.hamming743_eq_restrict_binaryHammingCode`).

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `hypercube_quantum`,
`stab_4_2_2`, `stab_8_3_2`, `xz_7_3_2`, `spc_4_3_2`, `parity_check`, `hamming743`,
`hamming844`.

## Main statements

* `CodeRelations.quantumReedMuller_0_1_3_eq_hypercubeCode`,
  `CodeRelations.code422_eq_reindex_hypercubeCode`: the `[[8, 3, 2]]` and `[[4, 2, 2]]` codes
  are hypercube codes.
* `CodeRelations.puncturedHypercubeCode_C_X`, `CodeRelations.puncturedHypercubeCode_C_Z`: the
  punctured hypercube code is the hypercube code punctured (`X`) and shortened (`Z`) at one
  qubit.
* `CodeRelations.code422_C_X_eq_dual_reedMuller12`: the `[[4, 2, 2]]` code is the CSS code of
  the `[4, 3, 2]` code.
* `CodeRelations.cube832_C_Z_eq_extendedHamming844`,
  `CodeRelations.cube832_dual_C_X_eq_reedMuller23`,
  `CodeRelations.puncturedHypercube_C_Z_eq_dual_binaryHammingCode`,
  `CodeRelations.puncturedHypercubeCode_C_X_eq_repetitionCode`: the stabilizers of the
  `[[8, 3, 2]]` and `[[7, 3, 2]]` codes through the extended Hamming, Hamming and single
  parity-check codes.
-/

open Module

namespace CodeRelations

/-! ### Hypercube codes -/

/-- **The `[[8, 3, 2]]` code is the hypercube code of dimension three**: `QRM(0, 1, 3)` is the
member `D = 3` of `CSSCode.hypercubeCode`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_2> ⊂
<https://errorcorrectionzoo.org/c/hypercube_quantum> -/
theorem quantumReedMuller_0_1_3_eq_hypercubeCode :
    quantumReedMuller_0_1_3 = CSSCode.hypercubeCode 1 :=
  rfl

/-- **The `[[4, 2, 2]]` code is the hypercube code of dimension two**: relabelled along the
book's numbering of the points of `F₂^2`, `CSSCode.hypercubeCode 0` (both stabilizer codes
`R(0, 2)`) is `Code422.css`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_4_2_2> ⊂
<https://errorcorrectionzoo.org/c/hypercube_quantum> -/
theorem code422_eq_reindex_hypercubeCode :
    Code422.css = (CSSCode.hypercubeCode 0).reindex (ReedMuller.bookPoint 2).symm := by
  have h : (reedMuller 0 2).comap
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (ReedMuller.bookPoint 2).symm).toLinearMap =
        Code422.classicalCode := by
    rw [comap_funCongrLeft_eq_restrict, Equiv.symm_symm, reedMuller_zero_eq_repetitionCode,
      restrict_repetitionCode, Code422.classicalCode_eq_span]
    rfl
  exact CSSCode.ext h.symm h.symm

/-- **Puncturing the hypercube code** (`X` stabilizers): the `X` stabilizers of the punctured
hypercube code are those of the hypercube code with the qubit `0` deleted.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_2> ~
<https://errorcorrectionzoo.org/c/xz_7_3_2> -/
theorem puncturedHypercubeCode_C_X (m : ℕ) :
    (CSSCode.puncturedHypercubeCode m).C_X =
      LinearCode.restrict Subtype.val (CSSCode.hypercubeCode m).C_X :=
  rfl

/-- **Shortening the hypercube code** (`Z` stabilizers): the `Z` stabilizers of the punctured
hypercube code are those of the hypercube code vanishing at the qubit `0`, with that qubit
deleted. With `puncturedHypercubeCode_C_X`, the `[[2^D - 1, D, 2]]` code is obtained from the
`[[2^D, D, 2]]` hypercube code by removing one qubit; for `D = 3` this is `[[7, 3, 2]]` from
`[[8, 3, 2]]`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_2> ~
<https://errorcorrectionzoo.org/c/xz_7_3_2> -/
theorem puncturedHypercubeCode_C_Z (m : ℕ) :
    (CSSCode.puncturedHypercubeCode m).C_Z = LinearCode.restrict Subtype.val
      ((CSSCode.hypercubeCode m).C_Z ⊓ LinearMap.ker (LinearMap.proj 0)) :=
  puncturedReedMullerEven_eq_shortened m (m + 2)

/-! ### Small CSS codes from classical codes -/

/-- **The `[[4, 2, 2]]` code is the CSS code of the `[4, 3, 2]` code**: both of its stabilizer
codes are the dual of the single parity-check code `ReedMuller12.code`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/spc_4_3_2> ~
<https://errorcorrectionzoo.org/c/stab_4_2_2> -/
theorem code422_C_X_eq_dual_reedMuller12 :
    Code422.css.C_X = ReedMuller12.code.dual ∧ Code422.css.C_Z = ReedMuller12.code.dual := by
  have h : Code422.classicalCode = ReedMuller12.code.dual := by
    rw [reedMuller12_eq_dual_repetitionCode, LinearCode.dual_dual, Code422.classicalCode_eq_span]
    rfl
  exact ⟨h, h⟩

/-- **The `Z` stabilizers of the `[[8, 3, 2]]` code form the `[8, 4, 4]` extended Hamming
code**, on the book's numbering of the points of `F₂^3`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming844> ~
<https://errorcorrectionzoo.org/c/stab_8_3_2> -/
theorem cube832_C_Z_eq_extendedHamming844 :
    (quantumReedMuller_0_1_3.reindex (ReedMuller.bookPoint 3).symm).C_Z =
      ExtendedHamming844.code := by
  change (reedMuller 1 3).comap _ = _
  rw [comap_funCongrLeft_eq_restrict, Equiv.symm_symm, ExtendedHamming844.restrict_reedMuller]

/-- **The `X` checks of the `[[8, 3, 2]]` code form the single parity-check code**: the dual
of its `X` stabilizer code is the `[8, 7, 2]` code `ReedMuller23.code`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/parity_check> ~
<https://errorcorrectionzoo.org/c/stab_8_3_2> -/
theorem cube832_dual_C_X_eq_reedMuller23 :
    (quantumReedMuller_0_1_3.reindex (ReedMuller.bookPoint 3).symm).C_X.dual =
      ReedMuller23.code := by
  change LinearCode.dual ((reedMuller 0 3).comap _) = _
  have h := dual_reedMuller 0 2
  rw [show 0 + 2 + 1 = 3 by norm_num] at h
  rw [comap_funCongrLeft_eq_restrict, Equiv.symm_symm, dual_restrict_equiv, h,
    ReedMuller23.restrict_reedMuller]

/-- **The `Z` stabilizers of the `[[7, 3, 2]]` code form the simplex code**, the dual of the
binary Hamming code with three checks: the `Z` checks of the punctured hypercube code with
`D = 3` are the Hamming checks. The binary Hamming code with three checks is `Hamming743.code`
up to relabelling (`CodeRelations.hamming743_eq_restrict_binaryHammingCode`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hamming743> ~
<https://errorcorrectionzoo.org/c/xz_7_3_2> -/
theorem puncturedHypercube_C_Z_eq_dual_binaryHammingCode :
    (CSSCode.puncturedHypercubeCode 1).C_Z = (binaryHammingCode (Fin 3)).dual :=
  puncturedReedMullerEven_one_eq_dual_binaryHammingCode 3

/-- **The `X` stabilizers of the punctured hypercube code form the repetition code**, the dual
of the single parity-check code of length `2^D - 1`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/parity_check> ~
<https://errorcorrectionzoo.org/c/xz_7_3_2> -/
theorem puncturedHypercubeCode_C_X_eq_repetitionCode (m : ℕ) :
    (CSSCode.puncturedHypercubeCode m).C_X =
      LinearCode.repetitionCode (ZMod 2) (CSSCode.PuncturedPoint m) := by
  change LinearCode.restrict Subtype.val (reedMuller 0 (m + 2)) = _
  rw [reedMuller_zero_eq_repetitionCode, restrict_repetitionCode]

end CodeRelations
