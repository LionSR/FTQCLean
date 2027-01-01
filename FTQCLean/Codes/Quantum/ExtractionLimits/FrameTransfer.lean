/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FramedSyndrome

/-!
# Adjoint of a Pauli frame correction

A byproduct changes the transfer of a tested Pauli only by its
commutation sign on the corresponding record.
-/

open Matrix Finset Pauli

namespace KrausFamily

variable {δ : Type} [Fintype δ] [DecidableEq δ] {K : KrausFamily (δ → F2) (δ → F2)}

private theorem conjugate_pauli (B P : Pauli δ) :
    toMatrix B * toMatrix P * (toMatrix B)ᴴ =
      (-1 : ℂ) ^ (Symp.form B.toSymp P.toSymp).val • toMatrix P := by
  have hu : toMatrix B * (toMatrix B)ᴴ = 1 := mem_unitaryGroup_iff.mp (toMatrix_mem_unitaryGroup B)
  rcases F2.eq_zero_or_eq_one (Symp.form B.toSymp P.toSymp) with h₀ | h₁
  · rw [toMatrix_mul_eq_iff.mpr h₀, Matrix.mul_assoc, hu, Matrix.mul_one, h₀]
    simp
  rw [toMatrix_mul_eq_neg_iff.mpr h₁, Matrix.neg_mul, Matrix.mul_assoc, hu, Matrix.mul_one, h₁,
    ZMod.val_one, pow_one, neg_one_smul]

theorem adjoint_unframe (K : KrausFamily (δ → F2) (δ → F2)) (F : K.Index → Pauli δ)
    (P : Pauli δ) :
    (K.unframe F).adjoint.map (toMatrix P) =
      ∑ i, (-1 : ℂ) ^ (Symp.form (F i).toSymp P.toSymp).val •
        ((K.op i)ᴴ * toMatrix P * K.op i) := by
  simp only [map_apply, unframe, adjoint, conjTranspose_mul, conjTranspose_conjTranspose]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (toMatrix _) (toMatrix _), ← Matrix.mul_assoc (toMatrix _ * _),
    conjugate_pauli, Matrix.smul_mul, Matrix.mul_smul]

/-- Discarding the output leaves the record probability unchanged, also
for a trace-decreasing subchannel. -/
theorem adjoint_unframe_one (K : KrausFamily (δ → F2) (δ → F2)) (F : K.Index → Pauli δ) :
    (K.unframe F).adjoint.map 1 = K.adjoint.map 1 := by
  have he := K.adjoint_unframe F 1
  simp only [map_one, GenPauli.toSymp_one, map_zero, ZMod.val_zero, pow_zero, one_smul,
    Matrix.mul_one] at he
  rw [he]
  simp only [map_apply, adjoint, Matrix.mul_one, conjTranspose_conjTranspose]

theorem IsTP.unframe (h : K.IsTP) (F : K.Index → Pauli δ) : (K.unframe F).IsTP := by
  have he := K.adjoint_unframe_one F
  simp only [map_apply, adjoint, Matrix.mul_one, conjTranspose_conjTranspose] at he
  exact he.trans h

end KrausFamily
