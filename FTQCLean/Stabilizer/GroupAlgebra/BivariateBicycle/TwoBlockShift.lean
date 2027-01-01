/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle

/-!
# Translations of two-block codes

The translations of the group act on both blocks of qubits of an abelian two-block code
(`CSSCode.abelianTwoBlock`), and preserve its `X`-logical candidates (the kernel of the
`Z`-checks) and its stabilizers. A low-weight search for logical operators may therefore start
from a qubit of the origin.

## Main statements

* `CSSCode.abelianTwoBlock_dual_C_Z_shift`: translations preserve the kernel of the `Z`-checks.
* `CSSCode.abelianTwoBlock_C_X_of_shift`: translations preserve the stabilizers.
-/

open Matrix

section Shift

variable {G : Type*} [AddCommGroup G]

/-- The translation by `g` of both blocks of qubits of a two-block code. -/
def twoBlockShift (g : G) : (G ⊕ G) ≃ (G ⊕ G) :=
  Equiv.sumCongr (Equiv.addRight g) (Equiv.addRight g)

/-- A nonzero vector has a translate with one of the two qubits of the origin. -/
theorem exists_twoBlockShift_ne_zero {u : G ⊕ G → F2} (hu : u ≠ 0) :
    ∃ g : G, u (twoBlockShift g (Sum.inl 0)) ≠ 0 ∨ u (twoBlockShift g (Sum.inr 0)) ≠ 0 := by
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hu
  rcases q with g | g
  · exact ⟨g, Or.inl (by simpa [twoBlockShift] using hq)⟩
  · exact ⟨g, Or.inr (by simpa [twoBlockShift] using hq)⟩

theorem twoBlockHX_shift (a b : G → F2) (g h : G) (p : G ⊕ G) :
    twoBlockMatrixHX (circMatrix a) (circMatrix b) h ((twoBlockShift g).symm p) =
      twoBlockMatrixHX (circMatrix a) (circMatrix b) (h + g) p := by
  cases p with
  | inl x =>
    simp only [twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.addRight_symm_apply, twoBlockMatrixHX_apply_inl, circMatrix_apply]
    congr 1
    abel
  | inr x =>
    simp only [twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.addRight_symm_apply, twoBlockMatrixHX_apply_inr, circMatrix_apply]
    congr 1
    abel

theorem twoBlockHZ_shift (a b : G → F2) (g h : G) (p : G ⊕ G) :
    twoBlockMatrixHZ (circMatrix a) (circMatrix b) h ((twoBlockShift g).symm p) =
      twoBlockMatrixHZ (circMatrix a) (circMatrix b) (h + g) p := by
  cases p with
  | inl x =>
    simp only [twoBlockMatrixHZ, twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.addRight_symm_apply, Matrix.of_apply, Sum.elim_inl, Matrix.transpose_apply,
      circMatrix_apply]
    congr 1
    abel
  | inr x =>
    simp only [twoBlockMatrixHZ, twoBlockShift, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.addRight_symm_apply, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply,
      circMatrix_apply]
    congr 1
    abel

/-- **Translations preserve the `X`-logical candidates**: the kernel of the `Z`-checks. -/
theorem CSSCode.abelianTwoBlock_dual_C_Z_shift [Fintype G] (a b : G → F2) (g : G)
    {u : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) :
    u ∘ twoBlockShift g ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual := by
  simp only [CSSCode.abelianTwoBlock, CSSCode.ofCommuting, CSSCode.ofCheck_C_Z,
    LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hu ⊢
  funext h
  have := congrFun hu (h + g)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at this ⊢
  rw [← this]
  refine Fintype.sum_equiv (twoBlockShift g) _ _ fun p => ?_
  rw [← twoBlockHZ_shift a b g h (twoBlockShift g p), Equiv.symm_apply_apply]

/-- **Translations preserve the stabilizers.** -/
theorem CSSCode.abelianTwoBlock_C_X_of_shift [Fintype G] (a b : G → F2) (g : G)
    {u : G ⊕ G → F2} (hu : u ∘ twoBlockShift g ∈ (CSSCode.abelianTwoBlock a b).C_X) :
    u ∈ (CSSCode.abelianTwoBlock a b).C_X := by
  simp only [CSSCode.abelianTwoBlock, CSSCode.ofCommuting, CSSCode.ofCheck_C_X] at hu ⊢
  obtain ⟨c, hc⟩ := LinearCode.mem_ofGenerator.1 hu
  refine LinearCode.mem_ofGenerator.2 ⟨fun h => c (h - g), ?_⟩
  funext p
  have := congrFun hc ((twoBlockShift g).symm p)
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Equiv.apply_symm_apply] at this ⊢
  rw [← this]
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun h => ?_
  simp only [Equiv.subRight_apply, twoBlockHX_shift, sub_add_cancel]

end Shift
