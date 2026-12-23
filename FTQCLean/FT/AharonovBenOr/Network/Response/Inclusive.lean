/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Changes
import FTQCLean.FT.AharonovBenOr.Network.Response.ReadVariation

/-!
# Inclusive sum equals the mixed linear execution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock SupportedChannel Function

namespace Net

variable [Fintype J] [DecidableEq J] [DecidableEq O]

theorem reports_inclusive (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (M : Act Q A A) (f : Wire B Q → O)
    (x : J → Mode) (F : Finset J) (ho : ∀ i ∈ F, i ∈ u.events) (hx : ∀ i ∈ F, x i = .actual) :
    inclusive (paths (u.reports d M f) x) F = born f (u.evaluate (changes d x F) M) := by
  induction F using Finset.induction_on generalizing x with
  | empty =>
    have he : changes d x ∅ = switches (enabled x) d := by
      funext j g
      simp [changes]
    rw [total, he, evaluate_run]
    rfl
  | @insert i F hi ih =>
    have hv := ho i (mem_insert_self _ _)
    have hf : ∀ j ∈ F, j ∈ u.events := fun j hj => ho j (mem_insert_of_mem hj)
    have he : ∀ j ∈ F, x j = .actual := fun j hj => hx j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ F, update x i .ideal j = .actual := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), he j hj]
    rw [reports_insert, ih x hf he, ih _ hf ht,
      changes_insert u d hu _ _ _ hv hi (hx i (mem_insert_self _ _)),
      LinearMap.sub_apply, read_sub]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
