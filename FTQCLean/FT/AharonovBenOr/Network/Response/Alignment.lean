/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Shadow

/-!
# The local requirement for a matching comparison

Only the two recipes at the specified symbols need to be matched.
The same names then appear in every block and at every level.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def Book.Aligned (P : Book G S m) (R : Companion G) : Prop :=
  ∀ {g f i o}, R.paired g f i o →
    Shadow R (gridLift S i) (gridLift S o) (P.recipe g) (P.recipe f)

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.grow (h : Shadow R i o u v) (hp : P.Aligned R) :
    Shadow R (gridLift S i) (gridLift S o) (P.grow u) (P.grow v) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact (hp h).index (Prod.mk j)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f =>
    rw [Book.grow, Book.grow]
    refine (e.both f).wires _ _ _ _ ?_ ?_ <;> rintro ⟨x | y, z⟩ <;> rfl
  | attach _ w e =>
    rw [Book.grow]
    exact (e.attach (P.grow w)).reroute _ _ (fun _ => rfl) (fun _ => rfl)
  | wires _ j k l n x y e =>
    rw [Book.grow, Book.grow]
    exact e.wires _ _ _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)
  | reroute _ j k x y e =>
    rw [Book.grow]
    exact e.reroute _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)

theorem Shadow.compile (h : Shadow R i o u v) (hp : P.Aligned R) (r : ℕ) :
    Shadow R (regionMap S r i) (regionMap S r o) (P.compile r u) (P.compile r v) := by
  induction r generalizing J A B C D with
  | zero => exact h
  | succ r ih => exact ih (h.grow hp)

end

end FTQCLean.AharonovBenOr.LevelReduction
