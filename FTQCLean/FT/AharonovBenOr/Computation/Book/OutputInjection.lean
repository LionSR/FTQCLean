/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedBook

/-!
# A hidden-output comparison embeds all visible sites
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem visible_injection {D : Companion G} {i : A → X} {o : B → Y}
    {u : Net G J A B} {v : Net G J X Y} (h : Shadow D i o u v) :
    Function.Injective o := by
  induction h with
  | same => exact Function.injective_id
  | sink _ h => exact fun x => ((D.empty h).false x).elim
  | thenDo _ _ _ h => exact h
  | both _ _ h k =>
    rintro (a | b) (c | d) he
    · exact congrArg Sum.inl (h (Sum.inl.inj he))
    · cases he
    · cases he
    exact congrArg Sum.inr (k (Sum.inr.inj he))
  | attach _ _ h => exact fun _ _ he => h (Sum.inl.inj he)
  | wires _ _ b _ d _ ho h =>
    intro a c he
    apply b.injective
    apply h
    rw [← ho, ← ho, he]
  | reroute _ _ d _ ho h =>
    intro a c he
    apply h
    rw [← ho, ← ho, he]

theorem grid_injection {i : A → B} (h : Function.Injective i) (S : Ports) :
    Function.Injective (gridLift S i) :=
  fun _ _ he => Prod.ext (h (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem blocks_injective :
    Function.Injective (blocks : Act Q (grid B S) (grid A S) → Act (words S Q) B A) := by
  intro M N e
  ext x y
  obtain ⟨x, rfl⟩ := (collect B S Q).symm.surjective x
  obtain ⟨y, rfl⟩ := (collect A S Q).symm.surjective y
  exact congrArg (fun T : Act (words S Q) B A => T x y) e

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
