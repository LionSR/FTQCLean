/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Permutations carrying one finite set to another
-/

open Finset

/-- Two finite sets of the same size are related by a permutation. -/
theorem Finset.exists_perm_map_eq {α : Type*} [Finite α] {S T : Finset α} (h : #S = #T) :
    ∃ τ : Equiv.Perm α, S.map τ.toEmbedding = T := by
  classical
  have := Fintype.ofFinite α
  have e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨Equiv.extendSubtype e, Finset.eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact Equiv.extendSubtype_mem e x hx
