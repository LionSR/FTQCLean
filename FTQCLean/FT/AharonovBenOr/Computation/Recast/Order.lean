/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Events

/-!
# The same sequence of time cuts is legal after substitution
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

variable {u z : Net G J A B} {v : Net H J A B}

def Parallel : {A B : Ports} → Net G J A B → Net H J A B → Prop
  | _, _, .both u v, y => ∃ a b, SameSites u a ∧ SameSites v b ∧ y = a.both b
  | _, _, _, _ => True

theorem SameSites.parallel (h : SameSites u v) : Parallel u v := by
  cases h with
  | par p q => exact ⟨_, _, p, q, rfl⟩
  | _ => exact trivial

theorem SameSites.reorder (h : SameSites u v) (k : Reorders u z) :
    ∃ y : Net H J A B, Reorders v y ∧ SameSites z y := by
  induction k with
  | refl => exact ⟨_, .refl _, h⟩
  | trans _ _ a b =>
    obtain ⟨_, hm, hs⟩ := a h
    obtain ⟨_, hn, ht⟩ := b hs
    exact ⟨_, hm.trans hn, ht⟩
  | seq _ _ a b =>
    cases h with
    | seq p q =>
      obtain ⟨_, hm, hs⟩ := a p
      obtain ⟨_, hn, ht⟩ := b q
      exact ⟨_, hm.seq hn, hs.seq ht⟩
  | par _ _ a b =>
    obtain ⟨_, _, p, q, rfl⟩ := h.parallel
    obtain ⟨_, hm, hs⟩ := a p
    obtain ⟨_, hn, ht⟩ := b q
    exact ⟨_, hm.par hn, hs.par ht⟩
  | ports _ i o a =>
    cases h with
    | ports p =>
      obtain ⟨_, hm, hs⟩ := a p
      exact ⟨_, hm.ports i o, hs.ports i o⟩
  | assoc =>
    cases h with
    | seq p q =>
      cases p with
      | seq a b => exact ⟨_, .assoc _ _ _, a.seq (b.seq q)⟩
  | swap _ _ _ _ h₁ h₂ =>
    obtain ⟨_, _, p, q, rfl⟩ := h.parallel
    cases p with
    | seq a b =>
      cases q with
      | seq c d =>
        exact ⟨_, .swap _ _ _ _ (a.ticks.symm.trans (h₁.trans c.ticks))
          (b.ticks.symm.trans (h₂.trans d.ticks)), (a.par c).seq (b.par d)⟩
  | spread _ _ i o =>
    cases h with
    | ports p =>
      cases p with
      | seq a b =>
        exact ⟨_, .spread _ _ _ _, (a.ports i (Equiv.refl _)).seq (b.ports (Equiv.refl _) o)⟩

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
