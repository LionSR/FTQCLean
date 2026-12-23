/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Support

/-!
# Stability of a readout from its one-coordinate tests

A sequence of changes on flagged wires stays in the populated
set. This fact is used when the damaged set spans several
children of another block.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}


def Adjacent (x y : Wire B Q) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

theorem stable_of_adjacent (f : Wire B Q → O)
    (h : ∀ x y, Populated U x → Populated U y → Adjacent x y → f x = f y) :
    Stable U f := by
  intro β hb x y hx hy
  suffices he : ∀ T : Finset B,
      f x = f (fun i => if i ∈ T then y i else x i) by simpa using he univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T _ ih =>
    let a : Wire B Q := fun j => if j ∈ T then y j else x j
    let b : Wire B Q := fun j => if j ∈ insert i T then y j else x j
    have hp (R : Finset B) : Populated U (fun j => if j ∈ R then y j else x j) := by
      apply hb.populate hx
      intro j hj
      change x j = if j ∈ R then y j else x j
      split
      · exact hy _ hj
      rfl
    have he : Adjacent a b := by
      refine ⟨i, fun j hj => ?_⟩
      simp only [a, b, mem_insert, hj, false_or]
    exact ih.trans (h a b (hp _) (hp _) he)

end

end FTQCLean.AharonovBenOr.LevelReduction
