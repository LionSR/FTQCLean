/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Slice

/-!
# Conditioning a joint pullback on a raw word while retaining the whole bank
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def atWords (B : Ports) (a b : Wire A Q) : Pull Q B (side A B) where
  toFun M := M.submatrix (Sum.elim a) (Sum.elim b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atWords_beside (a b : Wire A Q) (M : Act Q A A) (N : Act Q B B) :
    atWords B a b (beside M N) = M a b • N := rfl

theorem atWords_pair (x : Wire A Q) (M N : Act Q B A) (L : Pull Q C F) :
    (atWords C x x).comp (pullPair (sandwich M N) L) =
      ∑ b, ∑ c, (star (M b x) * N c x) • L.comp (atWords F b c) := by
  apply pull_ext
  intro V W
  rw [LinearMap.comp_apply, pullPair_apply, atWords_beside]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, LinearMap.sum_apply, Matrix.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, atWords_beside, map_smul, sandwich_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem atWords_router (c d : Wire S Q)
    (M N : Act Q (grid Q S) (grid (side one Q) S)) :
    (atWords (grid Q S) c d).comp (realign (connect Q S) (.refl _) (sandwich M N)) =
      sandwich (pickMatrix M c) (pickMatrix N d) := by
  apply LinearMap.ext
  intro V
  ext i j
  simp only [LinearMap.comp_apply, realign_sandwich, sandwich_apply, atWords,
    Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rfl

theorem through_order (L : Pull Q A B) (e : B ≃ B) (M N : Act Q B B) :
    L.comp (sandwich M N) =
      (realign (.refl _) e L).comp
        (sandwich (rename (.refl _) e M) (rename (.refl _) e N)) := by
  have he := realign_comp (.refl A) e (.refl B) L (sandwich M N)
  rw [realign_sandwich] at he
  exact he

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
