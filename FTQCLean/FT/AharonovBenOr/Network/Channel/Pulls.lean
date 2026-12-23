/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.LinkTensor

/-!
# Pullbacks and their tensor product

The vector space here contains general linear maps. In particular,
taking distinct left and right factors need not give a positive map.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
abbrev Pull (Q A B : Ports) := Act Q B B →ₗ[ℂ] Act Q A A

def sandwich (L R : Act Q B A) : Pull Q A B where
  toFun M := Lᴴ * M * R
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem sandwich_apply (L R : Act Q B A) (M : Act Q B B) :
    sandwich L R M = Lᴴ * M * R := rfl

theorem sandwich_one : sandwich (1 : Act Q A A) 1 = LinearMap.id := by
  apply LinearMap.ext
  intro M
  rw [sandwich_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem sandwich_comp (L R : Act Q B A) (U V : Act Q C B) :
    (sandwich L R).comp (sandwich U V) = sandwich (U * L) (V * R) := by
  apply LinearMap.ext
  intro M
  simp only [LinearMap.comp_apply, sandwich_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pull_sum (L : Device Q A B) : L.adjoint.map = ∑ i, sandwich (L.op i) (L.op i) := by
  apply LinearMap.ext
  intro M
  change ∑ i, (L.op i)ᴴ * M * ((L.op i)ᴴ)ᴴ = _
  simp only [LinearMap.sum_apply, sandwich_apply, Matrix.conjTranspose_conjTranspose]

theorem pull_ext {L R : Pull Q A (side B D)}
    (h : ∀ (M : Act Q B B) (N : Act Q D D), L (beside M N) = R (beside M N)) : L = R := by
  apply LinearMap.ext
  intro T
  rw [Matrix.matrix_eq_sum_single T]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, h]

def pullPair (L : Pull Q A B) (R : Pull Q C D) : Pull Q (side A C) (side B D) where
  toFun M := ∑ a, ∑ b, ∑ c, ∑ d,
    M ((split B D Q).symm (a, c)) ((split B D Q).symm (b, d)) •
      beside (L (Matrix.single a b 1)) (R (Matrix.single c d 1))
  map_add' _ _ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem pull_entries (L : Pull Q A B) (M : Act Q B B) (x y : Wire A Q) :
    L M x y = ∑ a, ∑ b, M a b * L (Matrix.single a b 1) x y := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem pullPair_apply (L : Pull Q A B) (R : Pull Q C D) (M : Act Q B B) (N : Act Q D D) :
    pullPair L R (beside M N) = beside (L M) (R N) := by
  ext x y
  simp only [pullPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.apply_symm_apply]
  conv_rhs => rw [pull_entries L, pull_entries R]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  ring

end

end FTQCLean.AharonovBenOr.LevelReduction
