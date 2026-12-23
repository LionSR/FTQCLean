/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Sites

/-!
# Names, times, ideal channels and struck wires of a substitution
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

variable {u : Net G J A B} {v : Net H J A B}

theorem SameSites.events (h : SameSites u v) : u.events = v.events := by
  induction h <;> simp_all only [Net.events]

theorem SameSites.ticks (h : SameSites u v) : u.ticks = v.ticks := by
  induction h <;> simp_all only [Net.ticks]

theorem SameSites.space (h : SameSites u v) : u.space = v.space := by
  induction h with
  | gate j g a i o _ =>
    rw [Net.space, Net.space, Net.space, Fintype.card_congr i, Fintype.card_congr o]
  | seq _ _ h k => exact congrArg₂ max h k
  | par _ _ h k => exact congrArg₂ (· + ·) h k
  | ports _ _ _ h => exact h

theorem SameSites.timed (h : SameSites u v) (hu : u.Timed) : v.Timed := by
  induction h with
  | gate => exact trivial
  | seq _ _ a b => exact ⟨a hu.1, b hu.2⟩
  | par x y a b => exact ⟨a hu.1, b hu.2.1, x.ticks.symm.trans (hu.2.2.trans y.ticks)⟩
  | ports _ _ _ h => exact h hu

theorem SameSites.strikes (h : SameSites u v) (a : J → Bool) : u.struck a = v.struck a := by
  induction h with
  | gate => rfl
  | seq _ _ _ k => exact k
  | par _ _ h k => exact congrArg₂ Sum.elim h k
  | ports _ _ o h => exact congrArg (· ∘ o) h

theorem SameSites.ideal (h : SameSites u v) : u.ideal.map = v.ideal.map := by
  induction h with
  | gate _ _ _ _ _ he => exact he.symm
  | seq _ _ h k =>
    apply LinearMap.ext
    intro M
    simp only [Net.ideal, Net.run, KrausFamily.map_comp] at h k ⊢
    rw [h, k]
  | par _ _ h k =>
    simp only [Net.ideal, Net.run, ← forward_product] at h k ⊢
    rw [h, k]
  | ports _ _ _ h =>
    simp only [Net.ideal, Net.run, ← forward_route] at h ⊢
    rw [h]

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
