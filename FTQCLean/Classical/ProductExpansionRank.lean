/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RobustCover

/-!
# Column and row spaces of dual tensor words

For an array `x : ι₁ × ι₂ → K`, let `X` be the span of its columns and `Y` the span of its rows.
If `x ∈ C₁ ⊞ C₂`, then (Kalachev–Panteleev, Lemma 8, one-sided form)

  `dim X ≤ dim (X ∩ C₁) + dim (Y ∩ C₂)`.

The proof is by duality. The map `u ↦ uᵀ x` sends `C₁^⊥` into `Y ∩ C₂`. Its kernel on `C₁^⊥` is
`C₁^⊥ ∩ X^⊥ = (C₁ + X)^⊥`, so its image has dimension `dim X - dim (X ∩ C₁)`.

Transposing gives the same bound with rows and columns exchanged. So a nonzero word whose column
space meets `C₁` in less than half its dimension cannot also have a row space meeting `C₂` in
less than half its dimension. This is the engine of the Kalachev–Panteleev zero-rectangle
argument.

## Main results

* `LinearCode.colSpace`, `LinearCode.rowSpace`.
* `LinearCode.finrank_map_rowComb_dual`: `dim (uᵀ x : u ∈ C₁^⊥) + dim (C₁ ∩ X) = dim X`.
* `LinearCode.finrank_colSpace_le`, `LinearCode.finrank_rowSpace_le`.
* `LinearCode.not_generic`: the two halving conditions are incompatible.

## References

* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973, Lemma 8.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]

/-- The span of the columns of an array. -/
def colSpace (x : ι₁ × ι₂ → K) : LinearCode K ι₁ :=
  LinearMap.range (Matrix.mulVecLin (Matrix.of fun i j => x (i, j)))

/-- The span of the rows of an array. -/
def rowSpace (x : ι₁ × ι₂ → K) : LinearCode K ι₂ :=
  LinearMap.range (rowComb x)

omit [Fintype ι₁] in
theorem colSpace_eq_span (x : ι₁ × ι₂ → K) :
    colSpace x = Submodule.span K (Set.range (col x)) := by
  rw [colSpace, Matrix.range_mulVecLin]
  rfl

omit [Fintype ι₁] in
theorem col_mem_colSpace (x : ι₁ × ι₂ → K) (j : ι₂) : col x j ∈ colSpace x := by
  rw [colSpace_eq_span]
  exact Submodule.subset_span ⟨j, rfl⟩

omit [Fintype ι₂] in
theorem rowComb_eq_vecMul (x : ι₁ × ι₂ → K) (u : ι₁ → K) :
    rowComb x u = u ᵥ* Matrix.of fun i j => x (i, j) := rfl

omit [Fintype ι₂] in
theorem colSpace_transp (x : ι₁ × ι₂ → K) : colSpace (transp x) = rowSpace x := by
  ext y
  simp only [colSpace, rowSpace, LinearMap.mem_range, Matrix.mulVecLin_apply,
    rowComb_eq_vecMul]
  have : (Matrix.of fun j i => transp x (j, i)) = (Matrix.of fun i j => x (i, j))ᵀ := rfl
  rw [this]
  simp only [Matrix.mulVec_transpose]

omit [Fintype ι₁] in
theorem rowSpace_transp (x : ι₁ × ι₂ → K) : rowSpace (transp x) = colSpace x := by
  rw [← colSpace_transp, transp_transp]

omit [Fintype ι₂] in
theorem rowSpace_eq_span (x : ι₁ × ι₂ → K) :
    rowSpace x = Submodule.span K (Set.range (row x)) := by
  rw [← colSpace_transp, colSpace_eq_span]
  rfl

omit [Fintype ι₂] in
theorem row_mem_rowSpace (x : ι₁ × ι₂ → K) (i : ι₁) : row x i ∈ rowSpace x := by
  rw [rowSpace_eq_span]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The kernel of `u ↦ uᵀ x` is the dual of the column space. -/
theorem ker_rowComb (x : ι₁ × ι₂ → K) : LinearMap.ker (rowComb x) = (colSpace x).dual := by
  classical
  set M : Matrix ι₁ ι₂ K := Matrix.of fun i j => x (i, j)
  ext u
  rw [LinearMap.mem_ker, mem_dual]
  constructor
  · rintro hu _ ⟨y, rfl⟩
    rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec]
    have : u ᵥ* M = rowComb x u := rfl
    rw [this, hu, zero_dotProduct]
  · intro hu
    funext j
    have := hu _ ⟨Pi.single j 1, rfl⟩
    rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
      dotProduct_single, mul_one] at this
    exact this

/-- **Rank of `C₁^⊥`-combinations of rows.** -/
theorem finrank_map_rowComb_dual (C₁ : LinearCode K ι₁) (x : ι₁ × ι₂ → K) :
    finrank K (C₁.dual.map (rowComb x)) + finrank K (C₁ ⊓ colSpace x : LinearCode K ι₁) =
      finrank K (colSpace x) := by
  set P := colSpace x
  have hrn := LinearMap.finrank_range_add_finrank_ker ((rowComb x).domRestrict C₁.dual)
  rw [LinearMap.range_domRestrict] at hrn
  have hk : finrank K (LinearMap.ker ((rowComb x).domRestrict C₁.dual)) =
      finrank K (C₁.dual ⊓ P.dual : LinearCode K ι₁) := by
    rw [LinearMap.ker_domRestrict, ker_rowComb, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ C₁.dual.injective_subtype _).finrank_eq
  rw [hk] at hrn
  have hdual : (C₁.dual ⊓ P.dual : LinearCode K ι₁) = (C₁ ⊔ P).dual := by
    rw [← dual_dual (C₁.dual ⊓ P.dual), dual_inf, dual_dual, dual_dual]
  rw [hdual] at hrn
  have e1 := finrank_dual_add_finrank C₁
  have e2 := finrank_dual_add_finrank (C₁ ⊔ P)
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq C₁ P
  omega

/-- **Kalachev–Panteleev, Lemma 8 (one-sided).** For `x ∈ C₁ ⊞ C₂`,
`dim X ≤ dim (X ∩ C₁) + dim (Y ∩ C₂)`. -/
theorem finrank_colSpace_le {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂) :
    finrank K (colSpace x) ≤
      finrank K (colSpace x ⊓ C₁ : LinearCode K ι₁) +
        finrank K (rowSpace x ⊓ C₂ : LinearCode K ι₂) := by
  have h := finrank_map_rowComb_dual C₁ x
  have hle : C₁.dual.map (rowComb x) ≤ rowSpace x ⊓ C₂ :=
    le_inf (LinearMap.map_le_range) (map_rowComb_dual_le hx)
  have := Submodule.finrank_mono hle
  rw [inf_comm] at h
  omega

/-- **Kalachev–Panteleev, Lemma 8 (transposed).** -/
theorem finrank_rowSpace_le {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂) :
    finrank K (rowSpace x) ≤
      finrank K (rowSpace x ⊓ C₂ : LinearCode K ι₂) +
        finrank K (colSpace x ⊓ C₁ : LinearCode K ι₁) := by
  have := finrank_colSpace_le (transp_mem_dualTensor hx)
  rwa [colSpace_transp, rowSpace_transp] at this

/-- **No generic dual tensor word.** The column space of `x ∈ C₁ ⊞ C₂` cannot meet `C₁` in less
than half its dimension while the row space meets `C₂` in less than half its dimension. -/
theorem not_generic {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂)
    (h₁ : 2 * finrank K (colSpace x ⊓ C₁ : LinearCode K ι₁) < finrank K (colSpace x))
    (h₂ : 2 * finrank K (rowSpace x ⊓ C₂ : LinearCode K ι₂) < finrank K (rowSpace x)) :
    False := by
  have := finrank_colSpace_le hx
  have := finrank_rowSpace_le hx
  omega

omit [Fintype ι₁] in
theorem colSpace_eq_bot_iff (x : ι₁ × ι₂ → K) : colSpace x = ⊥ ↔ x = 0 := by
  rw [colSpace_eq_span, Submodule.span_eq_bot]
  constructor
  · intro h
    funext ⟨i, j⟩
    exact congrFun (h _ ⟨j, rfl⟩) i
  · rintro rfl _ ⟨j, rfl⟩
    rfl

omit [Fintype ι₂] in
theorem rowSpace_eq_bot_iff (x : ι₁ × ι₂ → K) : rowSpace x = ⊥ ↔ x = 0 := by
  rw [← colSpace_transp, colSpace_eq_bot_iff]
  constructor
  · intro h
    funext ⟨i, j⟩
    exact congrFun h (j, i)
  · rintro rfl
    rfl

end LinearCode
