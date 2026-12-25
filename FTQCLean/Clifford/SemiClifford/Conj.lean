/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels

/-!
# Entrywise complex conjugation and the Clifford hierarchy

The entrywise complex conjugate of a Pauli matrix is a Pauli matrix (`conj_toMatrix`), so complex
conjugation preserves the Clifford group (`conjU_mem_clifford`) and the third level of the Clifford
hierarchy (`conjU_mem_hierarchy_three`). The inverse of a diagonal unitary is its complex
conjugate (`inv_eq_conjU_of_diag`). These are the facts used by Beigi and Shor
(arXiv:0810.5108, Section 1.1).
-/

open Matrix

namespace Clifford

namespace SemiClifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem star_I_pow (p : ZMod 4) :
    star (Complex.I ^ p.val) = Complex.I ^ (2 * p).val * Complex.I ^ p.val := by
  fin_cases p
  · change star (Complex.I ^ 0) = Complex.I ^ 0 * Complex.I ^ 0
    simp
  · change star (Complex.I ^ 1) = Complex.I ^ 2 * Complex.I ^ 1
    simp
  · change star (Complex.I ^ 2) = Complex.I ^ 0 * Complex.I ^ 2
    simp
  · change star (Complex.I ^ 3) = Complex.I ^ 2 * Complex.I ^ 3
    simp [pow_succ]

/-- **The complex conjugate of a Pauli matrix is a Pauli matrix.** -/
theorem conj_toMatrix (P : Pauli ι) :
    (toMatrix P).map star = toMatrix (Pauli.scalar (2 * P.phase) * P) := by
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  ext t s
  simp only [Matrix.map_apply, Matrix.smul_apply, toMatrix_apply, smul_eq_mul]
  split_ifs
  · rw [star_mul', star_I_pow, star_pow, star_neg, star_one]
    ring
  · simp

/-- The entrywise complex conjugate of a unitary. -/
def conjU (U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨(U : Matrix (ι → F2) (ι → F2) ℂ).map star, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff.mp U.property
    rw [Matrix.star_eq_conjTranspose] at h
    have h2 := congrArg (fun M : Matrix (ι → F2) (ι → F2) ℂ => M.map star) h
    have h3 : ((U : Matrix (ι → F2) (ι → F2) ℂ).map star)ᴴ =
        ((U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ).map star := by
      ext; simp
    rw [h3]
    simpa [Matrix.map_mul] using h2⟩

theorem coe_conjU (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    (conjU U : Matrix (ι → F2) (ι → F2) ℂ) = (U : Matrix (ι → F2) (ι → F2) ℂ).map star := rfl

theorem coe_inv (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose]; rfl

theorem conjU_mul (U V : Matrix.unitaryGroup (ι → F2) ℂ) :
    conjU (U * V) = conjU U * conjU V :=
  Subtype.ext (by simp [coe_conjU, Matrix.map_mul])

theorem conjU_inv (U : Matrix.unitaryGroup (ι → F2) ℂ) : conjU U⁻¹ = (conjU U)⁻¹ :=
  Subtype.ext (by rw [coe_inv, coe_conjU, coe_conjU, coe_inv]; ext; simp)

theorem conjU_conjU (U : Matrix.unitaryGroup (ι → F2) ℂ) : conjU (conjU U) = U :=
  Subtype.ext (by ext; simp [coe_conjU])

theorem conjU_toUnitary (P : Pauli ι) :
    conjU (toUnitary P) = toUnitary (Pauli.scalar (2 * P.phase) * P) :=
  Subtype.ext (by rw [coe_conjU, Pauli.coe_toUnitary, Pauli.coe_toUnitary, conj_toMatrix])

/-- **Complex conjugation preserves the Clifford group.** -/
theorem conjU_mem_clifford {C : Matrix.unitaryGroup (ι → F2) ℂ} (hC : C ∈ Clifford ι) :
    conjU C ∈ Clifford ι := by
  rw [Clifford.mem_iff] at hC ⊢
  intro P
  obtain ⟨Q, hQ⟩ := hC (Pauli.scalar (2 * P.phase) * P)
  refine ⟨Pauli.scalar (2 * Q.phase) * Q, ?_⟩
  have hP : toMatrix P = (toMatrix (Pauli.scalar (2 * P.phase) * P)).map star := by
    rw [← conj_toMatrix]; ext; simp
  rw [← conj_toMatrix, ← hQ, hP, coe_conjU]
  ext t s
  simp [Matrix.mul_apply, Matrix.map_apply, map_sum, Matrix.conjTranspose_apply]

/-- **Complex conjugation preserves the third level of the Clifford hierarchy.** -/
theorem conjU_mem_hierarchy_three {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ hierarchy ι 3) : conjU U ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff] at hU ⊢
  intro P
  have h := conjU_mem_clifford (hU (Pauli.scalar (2 * P.phase) * P))
  rw [conjU_mul, conjU_mul, conjU_inv, conjU_toUnitary] at h
  have hP : Pauli.scalar (2 * (Pauli.scalar (2 * P.phase) * P).phase) *
      (Pauli.scalar (2 * P.phase) * P) = P := by
    apply Pauli.toMatrix_injective
    rw [← conj_toMatrix, ← conj_toMatrix]
    ext; simp
  rwa [hP] at h

/-- A diagonal unitary. -/
def IsDiag (D : Matrix.unitaryGroup (ι → F2) ℂ) : Prop :=
  ∀ t s, t ≠ s → (D : Matrix (ι → F2) (ι → F2) ℂ) t s = 0

/-- **The inverse of a diagonal unitary is its complex conjugate.** -/
theorem inv_eq_conjU_of_isDiag {D : Matrix.unitaryGroup (ι → F2) ℂ} (hD : IsDiag D) :
    D⁻¹ = conjU D := by
  apply Subtype.ext
  rw [coe_inv, coe_conjU]
  ext t s
  by_cases h : t = s
  · subst h; simp
  · simp [hD t s h, hD s t (Ne.symm h)]

end SemiClifford

end Clifford
