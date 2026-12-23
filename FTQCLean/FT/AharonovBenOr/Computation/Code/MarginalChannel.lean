/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Rectangle

/-!
# Agreement of two correctors on different matrix-unit errors

The input can have coherence between distinct syndromes. Trace
preservation determines each off-diagonal coefficient as well.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}
open scoped ComplexOrder

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]

def ActsOn (K : KrausFamily Y Z) (V : Matrix Z X ℂ) (T : Matrix Y X ℂ) :=
  ∀ i, ∃ a : ℂ, K.op i * T = a • V

theorem ActsOn.cross {T U : Matrix Y X ℂ} (ht : ActsOn K V T) (hu : ActsOn K V U)
    (hk : K.IsTP) (hv : Vᴴ * V = 1) (x : X) (M : Matrix X X ℂ) :
    K.map (T * M * Uᴴ) = (Uᴴ * T) x x • (V * M * Vᴴ) := by
  choose a ha using ht
  choose b hb using hu
  have h : Uᴴ * T = ∑ i, (K.op i * U)ᴴ * (K.op i * T) := by
    simp only [Matrix.conjTranspose_mul]
    rw [show Uᴴ * T = Uᴴ * K.effect * T by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp hk, Matrix.mul_one]]
    rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  rw [KrausFamily.map_apply, h, Matrix.sum_apply, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have he : K.op i * (T * M * Uᴴ) * (K.op i)ᴴ =
      K.op i * T * M * (K.op i * U)ᴴ := by
    simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [he, ha, hb, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hv, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, smul_smul, mul_comm (a i)]

variable [DecidableEq D]

def CorrectsOn (e : Y ≃ D × C) (E : Matrix Y X ℂ) (V : Matrix Z X ℂ)
    (K : KrausFamily Y Z) :=
  ∀ d b, ActsOn K V (patch e d b E)

def errorsAt (e : Y ≃ D × C) (E : Matrix Y X ℂ) (I : Type) :
    Submodule ℂ (Matrix Y I ℂ) :=
  Submodule.span ℂ {M | ∃ (d b : D) (T : Matrix X I ℂ), M = patch e d b E * T}

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
