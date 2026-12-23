/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Extension

/-!
# Preservation by recursive substitution

Every retained coordinate projects to an entire child block. The
comparison is made at the same labels, for the same replacements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

def gridLift (S : Ports) (i : A → B) : grid A S → grid B S :=
  fun x => (i x.1, x.2)

def regionMap (S : Ports) : (r : ℕ) → {A B : Ports} → (A → B) → region S r A → region S r B
  | 0, _, _, i => i
  | r + 1, _, _, i => regionMap S r (gridLift S i)

theorem regionMap_id (S A : Ports) (r : ℕ) : regionMap S r (id : A → A) = id := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (grid A S)

theorem Coding.outcome_regionMap (c : Coding Q S) (r : ℕ) (i : A → B)
    (x : Wire (region S r B) Q) :
    c.outcome r A (x ∘ regionMap S r i) = c.outcome r B x ∘ i := by
  induction r generalizing A B with
  | zero => rfl
  | succ r ih =>
    exact congrArg (c.classicalRead A) (ih (gridLift S i) x)

variable {m : ℕ} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Extension.grow (h : Extension i o u v) (P : Book G S m) :
    Extension (gridLift S i) (gridLift S o) (P.grow u) (P.grow v) := by
  induction h with
  | same => exact Extension.same _
  | sink h => exact Extension.sink ⟨fun x => h.false x.1⟩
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

theorem Extension.compile (h : Extension i o u v) (P : Book G S m) (r : ℕ) :
    Extension (regionMap S r i) (regionMap S r o) (P.compile r u) (P.compile r v) := by
  induction r generalizing J A B C D with
  | zero => exact h
  | succ r ih => exact ih (h.grow P)

end

end FTQCLean.AharonovBenOr.LevelReduction
