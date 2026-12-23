/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ChromaticPolynomial
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Deletion–contraction and basic chromatic counts

Let `P(G, α)` be the number of proper colourings of `G` with colours `α`
(`ChromaticPolynomial.numProper`).

* `numProper_deleteEdge`: **deletion–contraction.**  For an edge `uv` of `G`,
  `P(G - uv) = P(G) + #{c proper for G - uv with c u = c v}`.  The last term counts the
  colourings of the contraction `G / uv`.
* `numProper_top`: the complete graph has `k (k-1) ⋯ (k-n+1)` proper colourings.
* `numProper_bot`: the edgeless graph has `kⁿ` proper colourings.
* `numProper_mono`: removing edges can only increase the number of proper colourings.
-/

open Finset

namespace ChromaticPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (α : Type*) [Fintype α] [DecidableEq α]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
lemma proper_iff_deleteEdge (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (c : V → α) :
    Proper G α c ↔ Proper (G.deleteEdges {s(u, v)}) α c ∧ c u ≠ c v := by
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y (G.deleteEdges_le _ hxy), h u v huv⟩
  · rintro ⟨h, hne⟩ x y hxy
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun h' => hne h'.symm
    · exact h x y (by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, by simpa using he⟩)

/-- **Deletion–contraction** for colouring counts. -/
theorem numProper_deleteEdge (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    numProper (G.deleteEdges {s(u, v)}) α =
      numProper G α + #{c : V → α | Proper (G.deleteEdges {s(u, v)}) α c ∧ c u = c v} := by
  rw [numProper, numProper, ← card_filter_add_card_filter_not
    (p := fun c : V → α => c u = c v)]
  rw [add_comm]
  congr 2
  · ext c
    simp only [mem_filter, mem_univ, true_and, proper_iff_deleteEdge α G huv]
  · ext c
    simp only [mem_filter, mem_univ, true_and]

/-- Removing edges can only increase the number of proper colourings. -/
theorem numProper_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) : numProper G α ≤ numProper H α := by
  apply card_le_card
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact fun x y hxy => hc x y (hle hxy)

/-- The complete graph: proper colourings are injections. -/
theorem numProper_top :
    numProper (⊤ : SimpleGraph V) α = (Fintype.card α).descFactorial (Fintype.card V) := by
  classical
  rw [← Fintype.card_embedding_eq, numProper]
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun c => ⟨c.val, fun x y hxy => by
        by_contra hne
        exact c.property x y hne hxy⟩
      invFun := fun e => ⟨e, fun x y hxy => fun h => hxy (e.injective h)⟩
      left_inv := fun c => rfl
      right_inv := fun e => rfl }

/-- The edgeless graph: every colouring is proper. -/
theorem numProper_bot : numProper (⊥ : SimpleGraph V) α = Fintype.card α ^ Fintype.card V := by
  rw [numProper, ← Fintype.card_fun, ← card_univ]
  congr 1
  ext c
  simp [Proper]

end ChromaticPolynomial
