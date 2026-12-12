/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Induced copies of the empty graph are independent sets

This relates `⊥ ⊴ H` to independent sets in `H`, a TODO in `Mathlib.Combinatorics.SimpleGraph.Copy`.

* `BotIndContained.bot_isIndContained_iff` : `⊥ ⊴ H ↔ ∃ f : V ↪ W, H.IsIndepSet (range f)`.
* `BotIndContained.bot_isIndContained_iff_not_indepSetFree` :
  `(⊥ : SimpleGraph (Fin n)) ⊴ H ↔ ¬H.IndepSetFree n`. The proof takes complements:
  `⊥ᶜ = ⊤` and `Hᶜ.CliqueFree n ↔ H.IndepSetFree n`.
* `BotIndContained.bot_isIndContained_iff_exists_isNIndepSet`, and the dual
  `BotIndContained.top_isIndContained_iff_exists_isNClique`.
* `BotIndContained.isIndContained_bot_iff` : `G ⊴ ⊥ ↔ G = ⊥ ∧ Nonempty (V ↪ W)`.
-/

namespace BotIndContained

open SimpleGraph

variable {V W : Type*} {H : SimpleGraph W}

/-- `⊥ ⊴ H` iff `H` has an independent set indexed by `V`. -/
theorem bot_isIndContained_iff :
    (⊥ : SimpleGraph V) ⊴ H ↔ ∃ f : V ↪ W, H.IsIndepSet (Set.range f) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    simp
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, fun {a b} => ?_⟩⟩
    simp only [bot_adj, iff_false]
    intro h
    exact hf ⟨a, rfl⟩ ⟨b, rfl⟩ h.ne h

/-- `⊥ ⊴ H` on `n` vertices iff `H` has an independent set of size `n`. -/
theorem bot_isIndContained_iff_not_indepSetFree {n : ℕ} :
    (⊥ : SimpleGraph (Fin n)) ⊴ H ↔ ¬H.IndepSetFree n := by
  rw [← compl_isIndContained_compl, compl_bot, top_isIndContained_iff_top_isContained,
    ← cliqueFree_compl, not_cliqueFree_iff_top_isContained]

/-- `⊥ ⊴ H` iff `H` has an `n`-independent set. -/
theorem bot_isIndContained_iff_exists_isNIndepSet {n : ℕ} :
    (⊥ : SimpleGraph (Fin n)) ⊴ H ↔ ∃ s, H.IsNIndepSet n s := by
  rw [bot_isIndContained_iff_not_indepSetFree, IndepSetFree]
  push Not
  rfl

/-- Dually, `⊤ ⊴ H` iff `H` has an `n`-clique. -/
theorem top_isIndContained_iff_exists_isNClique {n : ℕ} :
    (⊤ : SimpleGraph (Fin n)) ⊴ H ↔ ∃ s, H.IsNClique n s := by
  rw [top_isIndContained_iff_top_isContained, ← not_cliqueFree_iff_top_isContained, CliqueFree]
  push Not
  rfl

/-- The only graphs inducingly contained in an edgeless graph are edgeless. -/
theorem isIndContained_bot_iff {G : SimpleGraph V} :
    G ⊴ (⊥ : SimpleGraph W) ↔ G = ⊥ ∧ Nonempty (V ↪ W) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨?_, ⟨f.toEmbedding⟩⟩
    ext a b
    simpa using (f.map_rel_iff (a := a) (b := b)).symm
  · rintro ⟨rfl, ⟨f⟩⟩
    refine ⟨⟨f, ?_⟩⟩
    simp

/-- `H` is `n`-independent-set free iff it has no induced edgeless `n`-vertex subgraph. -/
theorem indepSetFree_iff_not_bot_isIndContained {n : ℕ} :
    H.IndepSetFree n ↔ ¬(⊥ : SimpleGraph (Fin n)) ⊴ H := by
  rw [bot_isIndContained_iff_not_indepSetFree, not_not]

end BotIndContained
