/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CSSReindexComp
import FTQCLean.Stabilizer.ProductCodes.Homological

/-!
# Relabelling the cells of a based chain complex

A `BasedComplex.CellEquiv C C'` is a bijection between the cells of `C` and of `C'` in every
degree that carries the boundary matrices of `C'` to those of `C`. The CSS codes of the two
complexes are then relabellings of each other (`BasedComplex.CellEquiv.css_eq`). Cell
relabellings are preserved by the homological tensor product (functoriality,
`BasedComplex.CellEquiv.tensor`), and the point is a unit for the tensor product
(`BasedComplex.CellEquiv.pointTensor`). The CSS code of the tensor product of two two-term
complexes is the hypergraph product, relabelled (`BasedComplex.css_tensor_ofMatrix`).

## Main definitions

* `BasedComplex.CellEquiv`: a relabelling of the cells of a based chain complex.
* `BasedComplex.CellEquiv.refl`, `BasedComplex.CellEquiv.symm`: the identity and the inverse.
* `BasedComplex.CellEquiv.tensor`: the tensor product of two cell relabellings.
* `BasedComplex.CellEquiv.pointTensor`: the unit law `C ≅ point ⊗ C`.

## Main results

* `BasedComplex.CellEquiv.css_eq`: relabelled complexes have relabelled CSS codes.
* `BasedComplex.tensorBlock_submatrix`: the blocks of the tensor boundary under relabelling.
* `BasedComplex.css_tensor_ofMatrix`: `((ofMatrix H₁).tensor (ofMatrix H₂ᵀ)).css 0` is
  `CSSCode.hgp H₁ H₂` relabelled along `twoTermEquiv₁ H₁ H₂`.
-/

open Matrix

namespace BasedComplex

/-- A relabelling of the cells of a based chain complex `C` by those of `C'`: bijections
`C.Cell n ≃ C'.Cell n` in every degree under which the boundary matrices of `C'` read as those
of `C`. -/
structure CellEquiv (C C' : BasedComplex) where
  /-- The bijection of the `n`-cells. -/
  equiv : ∀ n, C.Cell n ≃ C'.Cell n
  /-- The boundary matrices of `C'`, read through the bijections, are those of `C`. -/
  submatrix_d : ∀ n, (C'.d n).submatrix (equiv n) (equiv (n + 1)) = C.d n

namespace CellEquiv

variable {C C' C₁ C₁' C₂ C₂' : BasedComplex}

/-- The identity relabelling. -/
def refl (C : BasedComplex) : CellEquiv C C where
  equiv _ := Equiv.refl _
  submatrix_d _ := submatrix_id_id _

/-- The inverse relabelling. -/
def symm (e : CellEquiv C C') : CellEquiv C' C where
  equiv n := (e.equiv n).symm
  submatrix_d n := by
    rw [← e.submatrix_d n, submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
      submatrix_id_id]

/-- **Relabelled complexes have relabelled CSS codes**: the CSS code of `C` at degree `i + 1`
is that of `C'` with the qubits relabelled along the bijection of the `(i + 1)`-cells. -/
theorem css_eq (e : CellEquiv C C') (i : ℕ) :
    C.css i = (C'.css i).reindex (e.equiv (i + 1)).symm := by
  ext y
  · rw [CSSCode.mem_reindex_C_X, css_C_X, ← e.submatrix_d i,
      LinearCode.mem_ofGenerator_submatrix]
    rfl
  · rw [CSSCode.mem_reindex_C_Z, css_C_Z, ← e.submatrix_d (i + 1), transpose_submatrix,
      LinearCode.mem_ofGenerator_submatrix]
    rfl

end CellEquiv

/-- The blocks of the boundary matrix of a tensor product, read through relabellings of the
cells of the two factors, are those of the tensor product of the relabelled complexes. -/
theorem tensorBlock_submatrix {C₁ C₁' C₂ C₂' : BasedComplex} (e₁ : CellEquiv C₁ C₁')
    (e₂ : CellEquiv C₂ C₂') (a b a' b' : ℕ) :
    (tensorBlock C₁' C₂' a b a' b').submatrix ((e₁.equiv a).prodCongr (e₂.equiv b))
      ((e₁.equiv a').prodCongr (e₂.equiv b')) = tensorBlock C₁ C₂ a b a' b' := by
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨h₁, h₂⟩ := h1
    subst a' b'
    rw [tensorBlock_succ_left, tensorBlock_succ_left, ← e₁.submatrix_d a]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [kroneckerMap_apply, Matrix.one_apply, (e₂.equiv b).injective.eq_iff]
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨h₁, h₂⟩ := h2
      subst a' b'
      rw [tensorBlock_succ_right, tensorBlock_succ_right, ← e₂.submatrix_d b]
      ext ⟨x, y⟩ ⟨x', y'⟩
      simp [kroneckerMap_apply, Matrix.one_apply, (e₁.equiv a).injective.eq_iff]
    · rw [tensorBlock_eq_zero C₁ C₂ h1 h2, tensorBlock_eq_zero C₁' C₂' h1 h2]
      rfl

namespace CellEquiv

variable {C₁ C₁' C₂ C₂' : BasedComplex}

/-- **Functoriality of the tensor product** on cell relabellings: the cell `x ⊗ y` goes to
`e₁ x ⊗ e₂ y`. -/
def tensor (e₁ : CellEquiv C₁ C₁') (e₂ : CellEquiv C₂ C₂') :
    CellEquiv (C₁.tensor C₂) (C₁'.tensor C₂') where
  equiv _ := Equiv.sigmaCongrRight fun u => (e₁.equiv u.val.1).prodCongr (e₂.equiv u.val.2)
  submatrix_d _ := by
    ext ⟨u, p⟩ ⟨w, q⟩
    exact congrFun (congrFun (tensorBlock_submatrix e₁ e₂ u.val.1 u.val.2 w.val.1 w.val.2) p) q

/-- The point has no cells in positive degrees. -/
instance isEmpty_pointComplex_cell_succ : ∀ a, IsEmpty (pointComplex.Cell (a + 1))
  | 0 => (inferInstance : IsEmpty (Fin 0))
  | _ + 1 => (inferInstance : IsEmpty Empty)

/-- The `k`-cells of `point ⊗ C` are the `k`-cells of `C`. -/
def pointTensorCellEquiv (C : BasedComplex) (k : ℕ) :
    C.Cell k ≃ (pointComplex.tensor C).Cell k where
  toFun y := ⟨Antidiag.mk 0 k (zero_add k), ((⟨0, Nat.one_pos⟩ : Fin 1), y)⟩
  invFun z := match z with
    | ⟨⟨(0, _), h⟩, (_, y)⟩ =>
      cast (congrArg C.Cell (by simpa using Finset.mem_antidiagonal.1 h)) y
    | ⟨⟨(_ + 1, _), _⟩, (x, _)⟩ => isEmptyElim x
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨⟨⟨a, b⟩, h⟩, x, y⟩ := z
    cases a with
    | zero =>
      have hb : b = k := by simpa using Finset.mem_antidiagonal.1 h
      subst hb
      obtain rfl : x = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | succ a => exact isEmptyElim x

/-- **Unit law of the tensor product**: `C` is `point ⊗ C`, relabelled. -/
def pointTensor (C : BasedComplex) : CellEquiv C (pointComplex.tensor C) where
  equiv := pointTensorCellEquiv C
  submatrix_d n := by
    ext y y'
    change tensorBlock pointComplex C 0 n 0 (n + 1) ((⟨0, Nat.one_pos⟩ : Fin 1), y)
      ((⟨0, Nat.one_pos⟩ : Fin 1), y') = C.d n y y'
    rw [tensorBlock_succ_right]
    simp [kroneckerMap_apply]

end CellEquiv

section TwoTerm

variable {r₁ n₁ r₂ n₂ : Type}
  [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The tensor product of two two-term complexes is the hypergraph product**: the CSS code of
`(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)` at degree `1` is `CSSCode.hgp H₁ H₂` with the qubits
relabelled along `twoTermEquiv₁ H₁ H₂`. -/
theorem css_tensor_ofMatrix (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ((ofMatrix H₁).tensor (ofMatrix H₂ᵀ)).css 0 =
      (CSSCode.hgp H₁ H₂).reindex (twoTermEquiv₁ H₁ H₂).symm := by
  ext y
  · rw [CSSCode.mem_reindex_C_X, css_C_X, tensor_twoTerm_d0,
      LinearCode.mem_ofGenerator_submatrix]
    rfl
  · rw [CSSCode.mem_reindex_C_Z, css_C_Z, tensor_twoTerm_d1_transpose,
      LinearCode.mem_ofGenerator_submatrix]
    rfl

end TwoTerm

end BasedComplex
