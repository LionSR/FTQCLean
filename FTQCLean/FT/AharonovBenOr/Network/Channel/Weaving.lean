/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pulls

/-!
# Operations on tensor products of pullbacks

Product tests determine a linear map, so the results apply to
arbitrary entangled state preparations and observations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def weaving : Pull Q A B →ₗ[ℂ] Pull Q C D →ₗ[ℂ] Pull Q (side A C) (side B D) where
  toFun L :=
    { toFun := pullPair L
      map_add' := by
        intro R S
        apply pull_ext
        intro M N
        rw [LinearMap.add_apply, pullPair_apply, LinearMap.add_apply,
          pullPair_apply, pullPair_apply]
        ext
        simp [beside, mul_add]
      map_smul' := by
        intro z R
        apply pull_ext
        intro M N
        rw [RingHom.id_apply, LinearMap.smul_apply, pullPair_apply, LinearMap.smul_apply,
          pullPair_apply]
        ext
        simp [beside, mul_left_comm] }
  map_add' := by
    intro R S
    apply LinearMap.ext
    intro L
    change pullPair (R + S) L = pullPair R L + pullPair S L
    apply pull_ext
    intro M N
    rw [LinearMap.add_apply, pullPair_apply, LinearMap.add_apply, pullPair_apply, pullPair_apply]
    ext
    simp [beside, add_mul]
  map_smul' := by
    intro z R
    apply LinearMap.ext
    intro L
    change pullPair (z • R) L = z • pullPair R L
    apply pull_ext
    intro M N
    rw [LinearMap.smul_apply, pullPair_apply, LinearMap.smul_apply, pullPair_apply]
    ext
    simp [beside, mul_assoc]

theorem pullPair_sandwich (L R : Act Q B A) (U V : Act Q D C) :
    pullPair (sandwich L R) (sandwich U V) = sandwich (beside L U) (beside R V) := by
  apply pull_ext
  intro M N
  have he : (beside L U)ᴴ = beside Lᴴ Uᴴ := by
    rw [beside, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]
    rfl
  rw [pullPair_apply, sandwich_apply, sandwich_apply, sandwich_apply, he, beside_mul, beside_mul]

theorem pullPair_comp (L : Pull Q A B) (R : Pull Q C D) (U : Pull Q B E) (V : Pull Q D F) :
    pullPair (L.comp U) (R.comp V) = (pullPair L R).comp (pullPair U V) := by
  apply pull_ext
  intro M N
  rw [pullPair_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    pullPair_apply, pullPair_apply]

theorem pullPair_pull (L : Device Q A B) (R : Device Q C D) :
    pullPair L.adjoint.map R.adjoint.map = (tensorDevice L R).adjoint.map := by
  apply pull_ext
  intro M N
  rw [pullPair_apply, pull_tensor]

end

end FTQCLean.AharonovBenOr.LevelReduction
