/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pulls

/-!
# Rewiring observables

Port changes are invertible. New labels always refer to the same
physical letters on input and on output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def realign (i : C ≃ A) (o : D ≃ B) : Pull Q A B →ₗ[ℂ] Pull Q C D where
  toFun L := (rebase (move Q i) (move Q i)).comp
    (L.comp (rebase (move Q o.symm) (move Q o.symm)))
  map_add' := by
    intro L R
    simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' := by
    intro z L
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem realign_apply (i : C ≃ A) (o : D ≃ B) (L : Pull Q A B) (M : Act Q D D) :
    realign i o L M = rename i i (L (rename o.symm o.symm M)) := rfl

theorem realign_eq (i : C ≃ A) (o : D ≃ B) (L : Pull Q A B) (M : Act Q B B) :
    realign i o L (rename o o M) = rename i i (L M) := by
  have he : rename o.symm o.symm (rename o o M) = M := move_back o.symm M
  rw [realign_apply, he]

theorem realign_sandwich (i : C ≃ A) (o : D ≃ B) (L R : Act Q B A) :
    realign i o (sandwich L R) = sandwich (rename o i L) (rename o i R) := by
  apply LinearMap.ext
  intro M
  have he : (rename o i L)ᴴ = rename i o Lᴴ := Matrix.conjTranspose_submatrix _ _ _
  rw [← move_back o M, realign_eq, sandwich_apply, sandwich_apply, he,
    rename_mul, rename_mul]

theorem realign_pull (i : C ≃ A) (o : D ≃ B) (L : Device Q A B) :
    realign i o L.adjoint.map = (L.reindex (move Q i) (move Q o)).adjoint.map := by
  apply LinearMap.ext
  intro M
  rw [← move_back o M, realign_eq, pull_move]

theorem realign_comp (i : C ≃ A) (o : D ≃ B) (e : F ≃ E)
    (L : Pull Q A B) (R : Pull Q B E) :
    realign i e (L.comp R) = (realign i o L).comp (realign o e R) := by
  apply LinearMap.ext
  intro M
  rw [← move_back e M, realign_eq, LinearMap.comp_apply, LinearMap.comp_apply, realign_eq,
    realign_eq]

end

end FTQCLean.AharonovBenOr.LevelReduction
