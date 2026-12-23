/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.VisiblePair
import FTQCLean.FT.AharonovBenOr.Network.Channel.VisibleMove

/-!
# Pulling observations through actual channels

Composition, tensor products and port changes preserve the
Heisenberg equations. Only trace preservation is used to remove
an unobserved output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

theorem pull_one (K : Device Q A B) (h : K.IsTP) : K.adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp h

theorem pull_comp (L : Device Q A B) (R : Device Q B C) (M : Act Q C C) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem pull_reindex {U V W X : Type} [Fintype V] [Fintype X]
    (K : KrausFamily U V) (e : W ≃ U) (d : X ≃ V) (M : Matrix V V ℂ) :
    (K.reindex e d).adjoint.map (M.submatrix d d) = (K.adjoint.map M).submatrix e e := by
  ext x y
  simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.reindex,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

theorem pull_move (K : Device Q A B) (i : C ≃ A) (o : D ≃ B) (M : Act Q B B) :
    (K.reindex (move Q i) (move Q o)).adjoint.map (rename o o M) =
      rename i i (K.adjoint.map M) :=
  pull_reindex _ _ _ _

theorem pull_tensor (L : Device Q A B) (R : Device Q C D) (M : Act Q B B) (N : Act Q D D) :
    (tensorDevice L R).adjoint.map (beside M N) =
      beside (L.adjoint.map M) (R.adjoint.map N) := by
  rw [tensorDevice, beside, pull_reindex, beside, ← KrausFamily.map_prod]
  have he : (L.prod R).adjoint = L.adjoint.prod R.adjoint := by
    simp only [KrausFamily.prod, KrausFamily.adjoint, Matrix.conjTranspose_kronecker]
    rfl
  rw [he]

end

end FTQCLean.AharonovBenOr.LevelReduction
