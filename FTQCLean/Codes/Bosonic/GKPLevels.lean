/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPLattice
import FTQCLean.ForMathlib.Symplectic.Basis
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The number of logical levels of a GKP code

For a GKP code with stabilizer lattice `L` the index `[L^⊥ : L]` is the order of the group of
logical Pauli operators, which for a code space of dimension `d` is `d²`
(arXiv:quant-ph/0008040v3, §V; arXiv:2109.14645v2, eq. (18) and Theorem 1). Here we show,
for the lattice alone, that the index is always a perfect square, and define the number of
logical levels `d` as its square root; `d = |det M|` for the generator matrix `M`.

The square comes from linear algebra: the integer Gram matrix `A = M J Mᵀ` is alternating, and
the determinant of an alternating integer matrix is the square of an integer. We prove the latter
from the existence of symplectic bases over `ℚ`
(`LinearMap.BilinForm.exists_isSymplecticFamily_basis`), without Pfaffians.

## Main statements

* `Matrix.det_J`: `det J = 1`.
* `Matrix.isSquare_det_of_transpose_eq_neg`: an integer matrix with `Aᵀ = -A` has square
  determinant.
* `GKP.Code.relIndex_isSquare`, `GKP.Code.numLevels_sq`: `[L^⊥ : L] = d²`.
* `GKP.Code.numLevels_eq_abs_det`: `d = |det M|`.
-/

open Matrix Module
open LinearMap (BilinForm)

namespace Matrix

variable (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R]

/-- The determinant of the standard symplectic matrix is `1`. -/
theorem det_J : (J l R).det = 1 := by
  have h : J l R = fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1 := by
    simp only [J, fromBlocks_multiply]
    congr 1 <;> simp
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

variable {l}

/-- The determinant of an integer matrix `A` with `Aᵀ = -A` is a perfect square. -/
theorem isSquare_det_of_transpose_eq_neg (A : Matrix l l ℤ) (hA : Aᵀ = -A) : IsSquare A.det := by
  classical
  by_cases h0 : A.det = 0
  · exact ⟨0, by rw [h0, mul_zero]⟩
  set Aq : Matrix l l ℚ := A.map (Int.cast : ℤ → ℚ) with hAq
  have hdet : Aq.det = (A.det : ℚ) := by
    have := (Int.castRingHom ℚ).map_det A
    simp only [eq_intCast] at this
    rw [this]; rfl
  have hAqT : Aqᵀ = -Aq := by
    rw [hAq, ← Matrix.transpose_map, hA, Matrix.map_neg _ Int.cast_neg]
  set B : BilinForm ℚ (l → ℚ) := Matrix.toBilin' Aq
  have hB : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' Aq (by rw [hdet]; exact_mod_cast h0)
  have hAlt : B.IsAlt := by
    intro v
    have h1 : B v v = v ⬝ᵥ (Aq *ᵥ v) := Matrix.toBilin'_apply' Aq v v
    have h2 : v ⬝ᵥ (Aq *ᵥ v) = -(v ⬝ᵥ (Aq *ᵥ v)) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAqT,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [h1]
    linarith
  obtain ⟨n, x, z, hs, hcard₀⟩ := LinearMap.BilinForm.exists_isSymplecticFamily_basis hB hAlt
  have hcard : finrank ℚ (l → ℚ) = 2 * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact hcard₀
  set c := hs.basis hAlt hcard
  have hJ : BilinForm.toMatrix c B = J (Fin n) ℚ := hs.toMatrix_basis hAlt hcard
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℚ l) c B
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', hJ]
    at hchange
  -- reindex the columns of the change-of-basis matrix
  have hcardeq : Fintype.card (Fin n ⊕ Fin n) = Fintype.card l := by
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, ← hcard₀,
      Module.finrank_fintype_fun_eq_card]
  set e : (Fin n ⊕ Fin n) ≃ l := Fintype.equivOfCardEq hcardeq
  set P : Matrix l l ℚ := ((Pi.basisFun ℚ l).toMatrix c).submatrix id e.symm
  have hP : Pᵀ * Aq * P = (J (Fin n) ℚ).submatrix e.symm e.symm := by
    rw [← hchange, Matrix.submatrix_mul _ _ e.symm id e.symm Function.bijective_id,
      Matrix.submatrix_mul _ _ e.symm id id Function.bijective_id]
    rfl
  have hdetP := congrArg Matrix.det hP
  rw [Matrix.det_submatrix_equiv_self, det_J, det_mul, det_mul, det_transpose] at hdetP
  have hPne : P.det ≠ 0 := by
    intro hz; rw [hz] at hdetP; simp at hdetP
  have hsq : (A.det : ℚ) = (P.det)⁻¹ * (P.det)⁻¹ := by
    rw [← hdet]
    field_simp
    linarith [hdetP]
  exact Rat.isSquare_intCast_iff.1 ⟨_, hsq⟩

end Matrix

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Code

variable (C : Code ι)

/-- The integer Gram matrix of a GKP code is antisymmetric. -/
theorem gramInt_transpose : C.gramIntᵀ = -C.gramInt := by
  have h := C.toLattice.gram_transpose
  rw [C.gram_eq, ← Matrix.transpose_map, ← Matrix.map_neg _ Int.cast_neg] at h
  exact Matrix.map_injective Int.cast_injective h

/-- The index `[L^⊥ : L]` of a GKP code is a perfect square. -/
theorem relIndex_isSquare :
    IsSquare ((C.carrier.toAddSubgroup).relIndex (symplecticDual C.carrier).toAddSubgroup) := by
  rw [relIndex_eq]
  obtain ⟨k, hk⟩ := Matrix.isSquare_det_of_transpose_eq_neg C.gramInt C.gramInt_transpose
  exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul]⟩

/-- The number `d` of logical levels of a GKP code: the square root of `[L^⊥ : L]`
(arXiv:2109.14645v2, eq. (18)). -/
noncomputable def numLevels : ℕ :=
  Nat.sqrt ((C.carrier.toAddSubgroup).relIndex (symplecticDual C.carrier).toAddSubgroup)

/-- `[L^⊥ : L] = d²`: the group of logical operators has order `d²`. -/
theorem numLevels_sq :
    C.numLevels ^ 2 =
      (C.carrier.toAddSubgroup).relIndex (symplecticDual C.carrier).toAddSubgroup := by
  obtain ⟨k, hk⟩ := C.relIndex_isSquare
  rw [numLevels, hk, Nat.sqrt_eq, sq]

/-- The number of logical levels is `|det M|` (arXiv:2109.14645v2, eq. (18)). -/
theorem numLevels_eq_abs_det : (C.numLevels : ℝ) = |C.gen.det| := by
  have h : ((C.numLevels : ℝ)) ^ 2 = |C.gen.det| ^ 2 := by
    rw [sq_abs, ← C.relIndex_eq_det_sq, ← numLevels_sq]
    push_cast; rfl
  exact (pow_left_inj₀ (Nat.cast_nonneg _) (abs_nonneg _) two_ne_zero).1 h

/-- A GKP code has at least one logical level. -/
theorem one_le_numLevels : 1 ≤ C.numLevels := by
  have h := C.numLevels_eq_abs_det
  have hpos : 0 < |C.gen.det| := abs_pos.2 C.det_ne_zero
  rw [← h] at hpos
  exact_mod_cast hpos

end Code

end GKP
