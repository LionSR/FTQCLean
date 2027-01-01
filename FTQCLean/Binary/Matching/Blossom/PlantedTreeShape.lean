/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.EdmondsMatching
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Planted trees are trees (Definition 17.4)

Definition 17.4 of Gottesman's book calls a planted tree a *tree*: its edges `T` form a
connected acyclic graph on the outer and inner vertices. `Edmonds.PlantedTree`
(`FTQCLean.Binary.Matching.Blossom.EdmondsMatching`) records the other six properties of Definition
17.4 but not this one. This file adds it and shows that the two constructions of planted trees in
the library produce trees.

## Main results

* `Edmonds.PlantedTree.graph`: the simple graph on `V` whose edges are the tree edges `T`.
* `Edmonds.PlantedTree.IsTree`: **the tree condition of Definition 17.4**: every outer or
  inner vertex is joined to the root by a path of tree edges, and the graph of the tree edges
  is acyclic (`SimpleGraph.IsAcyclic`).
* `Edmonds.PlantedTree.isTree_single`: the one-vertex tree of an unmatched root is a tree.
* `Edmonds.PlantedTree.IsTree.grow`: **growing a planted tree (Subroutine 17.5, case 2)
  preserves the tree condition**: the new inner vertex `j` hangs off the outer vertex `i` and
  the new outer vertex `k` off `j`, two new leaves, so no cycle is created.
* `Edmonds.PlantedTree.IsTree.induce_isTree`: the tree condition is the Mathlib notion: the
  graph induced on the outer and inner vertices is a `SimpleGraph.IsTree`.
* `Edmonds.adjustTree_isTree`: the planted tree of the weight-adjustment example is a tree.

## Scope

`FTQCLean.Binary.Matching.Blossom.Algorithm` runs Edmonds' algorithm with labelled alternating walks
instead of stored planted trees (`Blossom.Inv`), so it does not go through
`Edmonds.PlantedTree`; the tree condition is proved here for the constructions of
`EdmondsMatching`, the ones the book's Subroutine 17.5 uses.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Definition 17.4, Subroutine 17.5).
-/

namespace Edmonds

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {E M : Finset (Sym2 V)}

namespace PlantedTree

/-- The graph on `V` whose edges are the tree edges of `t`. -/
def graph (t : PlantedTree E M) : SimpleGraph V := fromEdgeSet (t.T : Set (Sym2 V))

theorem graph_adj (t : PlantedTree E M) {u v : V} :
    t.graph.Adj u v ↔ s(u, v) ∈ t.T ∧ u ≠ v := by
  simp [graph]

/-- **Definition 17.4, the tree condition**: the tree edges join every outer and inner vertex
to the root, and they form no cycle. -/
structure IsTree (t : PlantedTree E M) : Prop where
  /-- Every vertex of the tree is joined to the root by tree edges. -/
  connected : ∀ v ∈ t.O ∪ t.I, t.graph.Reachable t.r v
  /-- The tree edges form no cycle. -/
  acyclic : t.graph.IsAcyclic

/-- **The one-vertex planted tree is a tree.** -/
theorem isTree_single (r : V) (hr : r ∉ cover M) : (single (E := E) r hr).IsTree where
  connected v hv := by
    simp only [single, union_empty, mem_singleton] at hv
    subst hv
    rfl
  acyclic := by
    have : (single (E := E) r hr).graph = ⊥ := by
      ext u v
      simp [graph_adj, single]
    rw [this]
    exact isAcyclic_bot

/-- A vertex outside the tree has no tree edge. -/
theorem not_adj_of_notMem (t : PlantedTree E M) {v : V} (hv : v ∉ t.O ∪ t.I) (w : V) :
    ¬t.graph.Adj v w := fun h =>
  t.notMem_edge_of_notMem hv ((t.graph_adj).1 h).1 (Sym2.mem_mk_left _ _)

/-- In the tree graph with one extra edge `j k` between two vertices outside the tree, the
vertices reachable from `j` are `j` and `k`. -/
theorem reachable_sup_edge (t : PlantedTree E M) {j k : V} (hj : j ∉ t.O ∪ t.I)
    (hk : k ∉ t.O ∪ t.I) {w : V} (h : (t.graph ⊔ SimpleGraph.edge j k).Reachable j w) :
    w = j ∨ w = k := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hadj ih =>
    rename_i u w'
    rcases hadj with hadj | hadj
    · rcases ih with rfl | rfl
      · exact absurd hadj (t.not_adj_of_notMem hj _)
      · exact absurd hadj (t.not_adj_of_notMem hk _)
    · rw [SimpleGraph.edge_adj] at hadj
      obtain ⟨h1, h2⟩ := hadj
      rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- A vertex outside the tree reaches only itself by tree edges. -/
theorem reachable_of_notMem (t : PlantedTree E M) {j w : V} (hj : j ∉ t.O ∪ t.I)
    (h : t.graph.Reachable j w) : w = j := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    subst ih
    exact absurd hadj (t.not_adj_of_notMem hj _)

theorem graph_grow (t : PlantedTree E M) (hM : IsMatching E M) {i j k : V} (hi : i ∈ t.O)
    (hj : j ∉ t.O ∪ t.I) (hk : k ∉ t.O ∪ t.I) (hjk : j ≠ k) (hij : s(i, j) ∈ E)
    (hmate : s(j, k) ∈ M) :
    (t.grow hM hi hj hk hjk hij hmate).graph =
      (t.graph ⊔ SimpleGraph.edge j k) ⊔ SimpleGraph.edge i j := by
  ext u v
  simp only [graph_adj, grow, mem_insert, sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨h | h | h, huv⟩
    · right
      rw [Sym2.eq_iff] at h
      exact ⟨h, huv⟩
    · left; right
      rw [Sym2.eq_iff] at h
      exact ⟨h, huv⟩
    · left; left
      exact ⟨h, huv⟩
  · rintro ((⟨h, huv⟩ | ⟨h, huv⟩) | ⟨h, huv⟩)
    · exact ⟨Or.inr (Or.inr h), huv⟩
    · refine ⟨Or.inr (Or.inl ?_), huv⟩
      rw [Sym2.eq_iff]
      exact h
    · refine ⟨Or.inl ?_, huv⟩
      rw [Sym2.eq_iff]
      exact h

/-- **Growing a planted tree preserves the tree condition** (Subroutine 17.5, case 2): the
inner vertex `j` and the outer vertex `k` are attached as two new leaves. -/
theorem IsTree.grow {t : PlantedTree E M} (ht : t.IsTree) (hM : IsMatching E M) {i j k : V}
    (hi : i ∈ t.O) (hj : j ∉ t.O ∪ t.I) (hk : k ∉ t.O ∪ t.I) (hjk : j ≠ k)
    (hij : s(i, j) ∈ E) (hmate : s(j, k) ∈ M) :
    (t.grow hM hi hj hk hjk hij hmate).IsTree := by
  have hiT : i ∈ t.O ∪ t.I := mem_union_left _ hi
  set G := (t.graph ⊔ SimpleGraph.edge j k) ⊔ SimpleGraph.edge i j with hG
  have hle : t.graph ≤ G := le_sup_left.trans le_sup_left
  have hadj_ij : G.Adj i j := by
    right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, fun h => hj (h ▸ hiT)⟩
  have hadj_jk : G.Adj j k := by
    left; right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hjk⟩
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [graph_grow]
    have hri : G.Reachable t.r i :=
      (ht.connected i hiT).mono hle
    change v ∈ insert k t.O ∪ insert j t.I at hv
    simp only [mem_union, mem_insert] at hv
    rcases hv with (rfl | hv) | (rfl | hv)
    · exact (hri.trans hadj_ij.reachable).trans hadj_jk.reachable
    · exact (ht.connected v (mem_union_left _ hv)).mono hle
    · exact hri.trans hadj_ij.reachable
    · exact (ht.connected v (mem_union_right _ hv)).mono hle
  · rw [graph_grow]
    refine IsAcyclic.sup_edge_of_not_reachable ?_
      (IsAcyclic.sup_edge_of_not_reachable ?_ ht.acyclic)
    · intro h
      rcases t.reachable_sup_edge hj hk h.symm with h' | h'
      · exact hj (h' ▸ hiT)
      · exact hk (h' ▸ hiT)
    · intro h
      exact hjk (t.reachable_of_notMem hj h).symm

/-- **The tree condition in Mathlib's sense**: the graph induced by the tree edges on the
outer and inner vertices is a tree (connected and acyclic). -/
theorem IsTree.induce_isTree {t : PlantedTree E M} (ht : t.IsTree) :
    (t.graph.induce (↑(t.O ∪ t.I) : Set V)).IsTree := by
  have hsupp : ∀ u v, t.graph.Adj u v → u ∈ t.O ∪ t.I ∧ v ∈ t.O ∪ t.I := by
    intro u v h
    by_contra hn
    rw [not_and_or] at hn
    rcases hn with hn | hn
    · exact t.not_adj_of_notMem hn v h
    · exact t.not_adj_of_notMem hn u h.symm
  have hroot : t.r ∈ t.O ∪ t.I := mem_union_left _ t.root
  have hreach : ∀ v, t.graph.Reachable t.r v → ∀ hv : v ∈ t.O ∪ t.I,
      (t.graph.induce (↑(t.O ∪ t.I) : Set V)).Reachable ⟨t.r, hroot⟩ ⟨v, hv⟩ := by
    intro v h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun _ => Reachable.refl _
    | @tail w v _ hadj ih =>
      intro hv
      have hw := (hsupp w v hadj).1
      exact (ih hw).trans (Adj.reachable (by simpa [induce_adj] using hadj))
  refine ⟨?_, ht.acyclic.induce _⟩
  rw [connected_iff_exists_forall_reachable]
  exact ⟨⟨t.r, hroot⟩, fun ⟨v, hv⟩ => hreach v (ht.connected v hv) hv⟩

end PlantedTree

/-- The planted tree of the weight-adjustment example is a tree. -/
theorem adjustTree_isTree : adjustTree.IsTree :=
  (PlantedTree.isTree_single _ _).grow _ _ _ _ _ _ _

end Edmonds
