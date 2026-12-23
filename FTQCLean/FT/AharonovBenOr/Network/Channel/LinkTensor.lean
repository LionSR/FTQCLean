/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Link

/-!
# Agreement for all joint observations

Factor matrix units and use linearity. The observable can depend
jointly on both outputs, even when the devices act separately.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

theorem side_single (x y : Wire (side A B) Q) (z : ℂ) :
    Matrix.single x y z =
      beside (Matrix.single ((split A B Q) x).1 ((split A B Q) y).1 z)
        (Matrix.single ((split A B Q) x).2 ((split A B Q) y).2 1) := by
  ext a b
  have e (u v : Wire (side A B) Q) : u = v ↔
      (split A B Q u).1 = (split A B Q v).1 ∧ (split A B Q u).2 = (split A B Q v).2 :=
    (split A B Q).injective.eq_iff.symm.trans Prod.ext_iff
  simp only [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, e]
  split_ifs <;> simp_all

theorem Link.both {i : A → C} {o : B → D} {L : Device Q A B} {R : Device Q C D}
    {f : E → H} {g : F → K} {U : Device Q E F} {V : Device Q H K}
    (h : Link i o L R) (k : Link f g U V) :
    Link (onBoth i f) (onBoth o g) (tensorDevice L U) (tensorDevice R V) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, expose_both, pull_tensor, pull_tensor, h, k, expose_both]

end

end FTQCLean.AharonovBenOr.LevelReduction
