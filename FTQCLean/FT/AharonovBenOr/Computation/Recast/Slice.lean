/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Events

/-!
# The complete set of joint errors allowed at a single time step
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

abbrev Transfer (Q A B : Ports) := Act Q A A →ₗ[ℂ] Act Q B B

def Permitted (z : Rows G J A B) (a : J → Bool) (L : Transfer Q A B) : Prop :=
  ∃ d : z.Noise a, (z.operate a d).map = L

def OneStep (s : B → Bool) (M L : Transfer Q A B) : Prop :=
  ∃ d : SliceFault Q s, (jointLift s d.val).map.comp M = L

variable {u : Net G J A B} {L₁ : Transfer Q A B}

theorem last_step (h : u.ticks = 1) (a : J → Bool) :
    Permitted (.last u h) a L₁ ↔ OneStep (u.struck a) u.ideal.map L₁ := by
  have he (d : SliceFault Q (u.struck a)) :
      ((Rows.last u h).operate a d).map = (jointLift (u.struck a) d.val).map.comp u.ideal.map :=
    LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
  exact exists_congr fun d => ⟨fun h => (he d).symm.trans h, fun h => (he d).trans h⟩

theorem next_step (h : u.ticks = 1) (t : Rows G J B C) (a : J → Bool)
    {M : Transfer Q A C} :
    Permitted (.cons u h t) a M ↔
      ∃ (L : Transfer Q A B) (N : Transfer Q B C),
        OneStep (u.struck a) u.ideal.map L ∧ Permitted t a N ∧ N.comp L = M := by
  have he (d : SliceFault Q (u.struck a)) (e : t.Noise a) :
      ((Rows.cons u h t).operate a (d, e)).map =
        (t.operate a e).map.comp ((jointLift (u.struck a) d.val).map.comp u.ideal.map) := by
    apply LinearMap.ext
    intro X
    change ((t.operate a e).comp ((jointLift (u.struck a) d.val).comp u.ideal)).map X = _
    rw [KrausFamily.map_comp, KrausFamily.map_comp]
    rfl
  constructor
  · rintro ⟨⟨d, e⟩, rfl⟩
    exact ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, (he d e).symm⟩
  rintro ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, rfl⟩
  exact ⟨(d, e), he d e⟩

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
