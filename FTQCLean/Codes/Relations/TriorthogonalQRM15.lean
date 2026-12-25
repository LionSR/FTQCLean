/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories
import FTQCLean.ForMathlib.Coding.RankCertificate

/-!
# The `[[15, 1, 3]]` code from a triorthogonal matrix

Bravyi and Haah (PRA 86, 052329 (2012), Section II) observe that the `[[15, 1, 3]]` punctured
quantum Reed–Muller code comes from a `5 × 15` triorthogonal matrix: its columns are the fifteen
nonzero points `x` of `𝔽₂⁴`, its logical row is the all-ones row, and its four stabilizer rows
are the coordinate functions `x ↦ x i`. This module builds that triorthogonal matrix and proves
that its CSS code is `QRM15`.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `stab_15_1_3`,
`quantum_triorthogonal`.

## Main statements

* `CodeRelations.qrm15Triorthogonal`: the triorthogonal matrix with logical row `1` and
  stabilizer rows the coordinate functions.
* `CodeRelations.qrm15Triorthogonal_toCSSCode`: its CSS code is `QRM15`.
-/

open Matrix Module

namespace CodeRelations

/-- The nonzero points of `𝔽₂⁴`, the qubits of `QRM15`. -/
abbrev QRM15Point : Type := {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The logical row of the triorthogonal matrix of `QRM15`: the all-ones row. -/
def qrm15G₁ : Matrix (Fin 1) QRM15Point F2 := Matrix.of fun _ _ => 1

/-- The stabilizer rows of the triorthogonal matrix of `QRM15`: the four coordinate functions. -/
def qrm15G₀ : Matrix (Fin 4) QRM15Point F2 := Matrix.of fun i x => x.val i

/-- A right inverse of the stacked matrix: the all-ones row is detected by the points `e₀`, `e₁`,
`e₀ + e₁`, and the coordinate row `i` by the points `e_{i+1}` and `e_i + e_{i+1}`. -/
def qrm15Inv : Matrix QRM15Point (Fin 1 ⊕ Fin 4) F2 := Matrix.of fun x s =>
  match s with
  | Sum.inl _ =>
      if x.val = ![1, 0, 0, 0] ∨ x.val = ![0, 1, 0, 0] ∨ x.val = ![1, 1, 0, 0] then 1 else 0
  | Sum.inr i => if x.val = (fun j => if j = i + 1 then 1 else 0) ∨
      x.val = (fun j => if j = i ∨ j = i + 1 then 1 else 0) then 1 else 0

/-- The stabilizer row `i` is the punctured monomial of `{i}`. -/
theorem qrm15G₀_row (i : Fin 4) : qrm15G₀.row i = puncturedMonomial {i} := by
  rw [puncturedMonomial_singleton]
  rfl

theorem qrm15Full_mul_qrm15Inv : Matrix.of (Sum.elim qrm15G₁.row qrm15G₀.row) * qrm15Inv = 1 := by
  decide +kernel

theorem qrm15G₀_mul_qrm15Inv : qrm15G₀ * qrm15Inv.submatrix id Sum.inr = 1 := by
  decide +kernel

/-- **The triorthogonal matrix of the `[[15, 1, 3]]` code** (Bravyi–Haah, arXiv:1209.2426v1,
Section II): columns the nonzero points of `𝔽₂⁴`, logical row the all-ones row of weight `15`,
stabilizer rows the four coordinate functions of weight `8`. Two distinct rows overlap in `4`
or `8` points, three distinct rows in `2` or `4` points.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_triorthogonal> -/
def qrm15Triorthogonal : TriorthogonalMatrix (Fin 1) (Fin 4) QRM15Point where
  G₁ := qrm15G₁
  G₀ := qrm15G₀
  linearIndependent := Matrix.linearIndependent_row_of_mul_eq_one qrm15Full_mul_qrm15Inv
  even_stabilizer_weight := by decide +kernel
  odd_logical_weight := by decide +kernel
  even_pairwise_overlap := by decide +kernel
  even_triple_overlap := by decide +kernel

/-- **The `[[15, 1, 3]]` code is the CSS code of a triorthogonal matrix** (Bravyi–Haah,
arXiv:1209.2426v1, Section II): the `X` stabilizers of `QRM15` are spanned by the coordinate
functions, and the dual of its `Z` stabilizer code is spanned by them together with the all-ones
word.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_1_3>,
<https://errorcorrectionzoo.org/c/quantum_triorthogonal> -/
theorem qrm15Triorthogonal_toCSSCode : qrm15Triorthogonal.toCSSCode = QRM15 := by
  have hX : qrm15Triorthogonal.toCSSCode.C_X = QRM15.C_X := by
    rw [TriorthogonalMatrix.toCSSCode_C_X]
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) ?_
    · change qrm15G₀.row i ∈ puncturedReedMullerEven 1 4
      rw [qrm15G₀_row]
      exact puncturedMonomial_mem_puncturedReedMullerEven (by simp) (by simp)
    · change finrank F2 (LinearCode.ofGenerator qrm15G₀) = _
      rw [LinearCode.finrank_ofGenerator_of_mul_eq_one qrm15G₀_mul_qrm15Inv, QRM15.finrank_C_X]
      rfl
  have hZ : LinearCode.ofGenerator qrm15Triorthogonal.fullMatrix = QRM15.C_Z.dual := by
    rw [QRM15.dual_C_Z_eq_puncturedReedMuller_one]
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun s => ?_)) ?_
    · rcases s with _ | i
      · exact one_mem_puncturedReedMuller 1 4
      · rw [TriorthogonalMatrix.fullMatrix_row_inr]
        change qrm15G₀.row i ∈ _
        rw [qrm15G₀_row]
        exact puncturedMonomial_mem_puncturedReedMuller (by simp)
    · change finrank F2 (LinearCode.ofGenerator (Matrix.of (Sum.elim qrm15G₁.row qrm15G₀.row))) = _
      rw [LinearCode.finrank_ofGenerator_of_mul_eq_one qrm15Full_mul_qrm15Inv,
        finrank_puncturedReedMuller (by omega)]
      decide
  refine CSSCode.ext hX ?_
  rw [TriorthogonalMatrix.toCSSCode_C_Z, hZ, LinearCode.dual_dual]

end CodeRelations
