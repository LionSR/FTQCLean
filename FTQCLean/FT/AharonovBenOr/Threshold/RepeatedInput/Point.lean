/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary

/-!
# Testing a linear response at one basis input

A comparison map for a damaged transition need only return the
right evaluation on that input. No positivity of auxiliary summands
in the joint expansion is required.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Point

def Matches (x y : Wire A Q) (L R : Pull Q A B) :=
  ∀ X, L X x x = R X y y

def copies (x y : Wire A Q) (U : PullSpace Q A B) : PullSpace Q A B where
  carrier := {L | ∃ R ∈ U, Matches x y L R}
  zero_mem' := ⟨0, U.zero_mem, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨R, hr, hm⟩ ⟨T, ht, hn⟩
    refine ⟨_, U.add_mem hr ht, fun X => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_apply, Matrix.add_apply, hm, hn]
  smul_mem' := by
    rintro z _ ⟨R, hr, hm⟩
    refine ⟨_, U.smul_mem z hr, fun X => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_apply, Matrix.smul_apply, hm]

variable {x y : Wire A Q} {L R : Pull Q A B}

theorem any (x y : Wire A Q) (L : Pull Q A B) : L ∈ copies x y ⊤ := by
  let M : Pull Q A B := {
    toFun X := L X x x • (1 : Act Q A A)
    map_add' X Y := by rw [map_add, Matrix.add_apply, add_smul]
    map_smul' z X := by rw [map_smul, Matrix.smul_apply, smul_smul]; rfl }
  refine ⟨M, Submodule.mem_top, fun X => ?_⟩
  change L X x x = (L X x x • (1 : Act Q A A)) y y
  simp

theorem Matches.both {M N : Pull Q C D} {a b : Wire (side A C) Q}
    (h : Matches (split A C Q a).1 (split A C Q b).1 L R)
    (k : Matches (split A C Q a).2 (split A C Q b).2 M N) :
    Matches a b (pullPair L M) (pullPair R N) := by
  intro X
  simp only [pullPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, h _, k _]

theorem Matches.route (i : C ≃ A) (o : D ≃ B) {a b : Wire C Q}
    (h : Matches (move Q i a) (move Q i b) L R) :
    Matches a b (realign i o L) (realign i o R) :=
  fun X => h (rename o.symm o.symm X)

end Point

end

end FTQCLean.AharonovBenOr.LevelReduction
