/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Relation
import Mathlib.Order.Extension.Linear

/-!
# Topological sorting

For a relation `E` (the edges of a directed graph) on a finite type:

* `TopologicalSort.acyclic_iff`: `E` has no directed cycle (`TransGen E` is irreflexive) iff
  there is an injective ranking `f : α → ℕ` with `f u < f v` along every edge — a
  **topological order**;
* `TopologicalSort.exists_source`: a nonempty finite acyclic digraph has a source (a vertex
  without incoming edges), the basis of Kahn's algorithm;
* `TopologicalSort.exists_sink`: dually, it has a sink.
-/

namespace TopologicalSort

open Relation

variable {α : Type*} (E : α → α → Prop)

/-- `E` has no directed cycle. -/
def Acyclic : Prop := ∀ a, ¬ TransGen E a a

/-- The reachability order of an acyclic relation. -/
def Reach (_hE : Acyclic E) := α

variable {E}

instance (hE : Acyclic E) : PartialOrder (Reach E hE) where
  le := ReflTransGen E
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm u v h1 h2 := by
    by_contra hne
    rcases reflTransGen_iff_eq_or_transGen.mp h1 with h | h
    · exact hne h.symm
    rcases reflTransGen_iff_eq_or_transGen.mp h2 with h' | h'
    · exact hne h'
    exact hE u (h.trans h')

/-- Rank in a linear extension: the number of strictly smaller elements. -/
noncomputable def rank [Fintype α] (hE : Acyclic E) (u : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : α =>
    toLinearExtension (show Reach E hE from w) < toLinearExtension (show Reach E hE from u)).card

theorem rank_lt [Fintype α] (hE : Acyclic E) {u v : α}
    (h : toLinearExtension (show Reach E hE from u) < toLinearExtension (show Reach E hE from v)) :
    rank hE u < rank hE v := by
  classical
  unfold rank
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans h
  · have : u ∈ Finset.univ.filter fun w : α => toLinearExtension (show Reach E hE from w) <
        toLinearExtension (show Reach E hE from v) := by
      simpa using h
    have := hsub this
    simp at this

/-- **Topological sorting**: a finite relation is acyclic iff it admits an injective ranking
increasing along every edge. -/
theorem acyclic_iff [Finite α] :
    Acyclic E ↔ ∃ f : α → ℕ, Function.Injective f ∧ ∀ u v, E u v → f u < f v := by
  constructor
  · intro hE
    have := Fintype.ofFinite α
    let L : Reach E hE → LinearExtension (Reach E hE) := toLinearExtension
    have hstrict : ∀ u v, E u v → L u < L v := fun u v he => by
      have hle : (show Reach E hE from u) ≤ (show Reach E hE from v) := ReflTransGen.single he
      have hne : u ≠ v := fun h => by subst h; exact hE u (TransGen.single he)
      have hlt : (show Reach E hE from u) < (show Reach E hE from v) := lt_of_le_of_ne hle hne
      exact lt_of_le_of_ne (toLinearExtension.monotone hlt.le) hne
    refine ⟨rank hE, fun u v huv => ?_, fun u v he => rank_lt hE (hstrict u v he)⟩
    by_contra hne
    rcases lt_or_gt_of_ne (show L u ≠ L v from hne) with h | h
    · exact absurd huv (rank_lt hE h).ne
    · exact absurd huv (rank_lt hE h).ne'
  · rintro ⟨f, -, hf⟩ a ha
    have : ∀ {u v}, TransGen E u v → f u < f v := fun h => by
      induction h with
      | single he => exact hf _ _ he
      | tail _ he ih => exact ih.trans (hf _ _ he)
    exact lt_irrefl _ (this ha)

/-- **Sources exist**: a nonempty finite acyclic digraph has a vertex with no incoming edge. -/
theorem exists_source [Finite α] [Nonempty α] (hE : Acyclic E) : ∃ u, ∀ w, ¬ E w u := by
  obtain ⟨f, -, hf⟩ := acyclic_iff.mp hE
  obtain ⟨u, hu⟩ := Finite.exists_min f
  exact ⟨u, fun w he => absurd (hu w) (not_le.mpr (hf w u he))⟩

/-- **Sinks exist**: a nonempty finite acyclic digraph has a vertex with no outgoing edge. -/
theorem exists_sink [Finite α] [Nonempty α] (hE : Acyclic E) : ∃ u, ∀ w, ¬ E u w := by
  obtain ⟨f, -, hf⟩ := acyclic_iff.mp hE
  obtain ⟨u, hu⟩ := Finite.exists_max f
  exact ⟨u, fun w he => absurd (hu w) (not_le.mpr (hf u w he))⟩

end TopologicalSort
